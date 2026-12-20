import Lean23J

/-!
# Lean24M：下界有限动作的组合规约

本模块在命名空间 `DT.Lean24M` 中为任意 `p : Plan` 提供：
1. `Agrees` / `Tiles` 的对称性（基于 `support_swap` 与 `rightTag_symm`）及二元并集、指标并集、
   线性序无序对（含对角）分解等价定理。
2. `Plan.Compare 1`（及任意 `lag : ℕ`）的 `p.pool` 简化规约：
   仅需保持 `base` 与四个 `start` 不变，外加 `∀ d < 5, Tiles p.built p.pool p.unit (p.group d)`，
   即可由 `DT.Lean23J` 自动推出 `early` 与 `periodic`。
3. `p.head` 与 `p.unit` 的可枚举 `Fin 8` 部件索引 `headPart` 与 `unitPart`：
   - `headPart`: `central`, `upper (-p.X)`, `lower (-p.X)`, `rz`, `rc`, `rb`, `rt`, `ru`；
   - `unitPart`: `turn`, `{p.topSite}`, `p.rep 1 '' p.upper p.H`, `p.rep 1 '' p.lower p.H`,
     `rw0`, `rp0`, `rr0`, `range p.extra`；
   并提供完整成员覆盖、集合等式与 `p.pool` 包含引理。
4. 有限 `Tiles` 展开与回缩定理，覆盖：
   - `PoolUnitReduced`（全 `Fin 8` 分解，`unit` 仅用 `p.pool`，推出任意 `p.Compare lag` 与 `p.Compare 1`）；
   - `Compare1SplitPeriodic`（保留 `base`/`start`/`early`，将 `periodic` 无损分解至 `Fin 8` 部件，
     与 `p.Compare 1` 双向等价）；
   - `SplitCompare1`（保留 `early` 使用 `p.built.K`，`base`/`start`/`early`/`periodic` 全部无损分解至
     `Fin 8` 部件，且 `base`/`earlySelf`/`periodicSelf` 仅需无序对 `a ≤ b`，与 `p.Compare 1` 双向等价）；
   - 局部 `periodic` 部件从第 `0` 层 `p.pool` 向上平移的辅助定理 `periodic_part_of_unit_part`。
-/

open Real Set DT DT.Layer20 DT.Lean16H DT.Lean23J
open scoped Classical

namespace DT.Lean24M
noncomputable section

/-! ## 第一部分：`Agrees` / `Tiles` 的对称性与并集分解 -/

/-- `Agrees` 方向翻转：利用 `support_swap` 与 `rightTag_symm`。 -/
theorem agrees_symm {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : Agrees D W x y) : Agrees D W y x := by
  intro s v hsupp hgap
  have hsupp' : Support W x.1 y.1 s v := support_swap hsupp
  have hgap' : dist x.1 y.1 < |y.2 - x.2| := by
    rw [dist_comm, abs_sub_comm]
    exact hgap
  obtain ⟨hne, htag⟩ := h s v hsupp' hgap'
  exact ⟨hne.symm, rightTag_symm D x.1 y.1 htag⟩

/-- `Agrees` 对称等价。 -/
theorem agrees_comm {D : RealConfigJointData} {W : Set P} {x y : Site} :
    Agrees D W x y ↔ Agrees D W y x :=
  ⟨agrees_symm, agrees_symm⟩

/-- `Tiles` 方向翻转。 -/
theorem tiles_symm {D : RealConfigJointData} {W : Set P} {A B : Part}
    (h : Tiles D W A B) : Tiles D W B A :=
  fun y hy x hx => agrees_symm (h x hx y hy)

/-- `Tiles` 对称等价。 -/
theorem tiles_comm {D : RealConfigJointData} {W : Set P} {A B : Part} :
    Tiles D W A B ↔ Tiles D W B A :=
  ⟨tiles_symm, tiles_symm⟩

/-- `Tiles` 对左、右点集均反单调。 -/
theorem tiles_mono_parts {D : RealConfigJointData} {W : Set P} {A A' B B' : Part}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : Tiles D W A B) : Tiles D W A' B' :=
  fun x hx y hy => h x (hA hx) y (hB hy)

/-- `Tiles` 在左并集上的分解等价。 -/
theorem tiles_union_left_iff {D : RealConfigJointData} {W : Set P} {A B C : Part} :
    Tiles D W (A ∪ B) C ↔ Tiles D W A C ∧ Tiles D W B C := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x (Or.inl hx) y hy, fun x hx y hy => h x (Or.inr hx) y hy⟩
  · rintro ⟨hA, hB⟩ x (hx | hx) y hy
    · exact hA x hx y hy
    · exact hB x hx y hy

/-- `Tiles` 在右并集上的分解等价。 -/
theorem tiles_union_right_iff {D : RealConfigJointData} {W : Set P} {A B C : Part} :
    Tiles D W A (B ∪ C) ↔ Tiles D W A B ∧ Tiles D W A C := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x hx y (Or.inl hy), fun x hx y hy => h x hx y (Or.inr hy)⟩
  · rintro ⟨hB, hC⟩ x hx y (hy | hy)
    · exact hB x hx y hy
    · exact hC x hx y hy

/-- `Tiles` 在两侧指标并集上的分解等价。 -/
theorem tiles_iUnion_iff {D : RealConfigJointData} {W : Set P}
    {α β : Type*} (F : α → Part) (G : β → Part) :
    Tiles D W (⋃ a, F a) (⋃ b, G b) ↔ ∀ a b, Tiles D W (F a) (G b) := by
  constructor
  · intro h a b x hx y hy
    exact h x (mem_iUnion.mpr ⟨a, hx⟩) y (mem_iUnion.mpr ⟨b, hy⟩)
  · intro h x hx y hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    exact h a b x ha y hb

/-- 由全部指标对推出两侧指标并集的 `Tiles`。 -/
theorem tiles_iUnion_of_forall {D : RealConfigJointData} {W : Set P}
    {α β : Type*} (F : α → Part) (G : β → Part)
    (h : ∀ a b, Tiles D W (F a) (G b)) :
    Tiles D W (⋃ a, F a) (⋃ b, G b) :=
  (tiles_iUnion_iff F G).mpr h

/-- 指标并集对自身的无序对（含对角 `a ≤ b`）归约。 -/
theorem tiles_iUnion_self_of_le {D : RealConfigJointData} {W : Set P}
    {α : Type*} [LinearOrder α] (F : α → Part)
    (h : ∀ a b : α, a ≤ b → Tiles D W (F a) (F b)) :
    Tiles D W (⋃ a, F a) (⋃ a, F a) := by
  intro x hx y hy
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  obtain ⟨b, hb⟩ := mem_iUnion.mp hy
  rcases le_total a b with hab | hba
  · exact h a b hab x ha y hb
  · exact agrees_symm (h b a hba y hb x ha)

/-- 指标并集对自身与无序对（含对角 `a ≤ b`）检查完全等价。 -/
theorem tiles_iUnion_self_iff_le {D : RealConfigJointData} {W : Set P}
    {α : Type*} [LinearOrder α] (F : α → Part) :
    Tiles D W (⋃ a, F a) (⋃ a, F a) ↔ ∀ a b : α, a ≤ b → Tiles D W (F a) (F b) := by
  constructor
  · intro h a b _
    exact (tiles_iUnion_iff F F).mp h a b
  · exact tiles_iUnion_self_of_le F

/-! ## 第二部分：`Plan.rep` / `Plan.group` 与 `Plan.Compare 1` 的 `p.pool` 规约 -/

/-- `p.rep 0` 为恒等映射。 -/
theorem rep_zero (p : Plan) (a : Site) : p.rep 0 a = a := by
  rcases a with ⟨x, l⟩
  unfold Plan.rep
  rw [DT.simIter_zero, DT.Lean13E.labelIter_zero]

/-- `p.group 0 = p.unit`。 -/
theorem group_zero (p : Plan) : p.group 0 = p.unit := by
  unfold Plan.group
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [rep_zero]
    exact ha
  · intro hz
    exact ⟨z, hz, rep_zero p z⟩

/-- 连续两次 `p.rep` 复合等于指数相加。 -/
theorem rep_image_rep (p : Plan) (n m : ℕ) (A : Part) :
    p.rep n '' (p.rep m '' A) = p.rep (n + m) '' A := by
  rw [image_image]
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rep_add p n m a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (rep_add p n m a).symm⟩

/-- 若 `∀ d < 5, Tiles p.built p.pool p.unit (p.group d)`，则所有层间 `p.pool` 偏移对均成立。 -/
theorem tiles_group_pool_of_pool_unit (p : Plan)
    (hunit : ∀ d < 5, Tiles p.built p.pool p.unit (p.group d)) :
    ∀ i d, d < 5 → Tiles p.built p.pool (p.group i) (p.group (i + d)) := by
  intro i d hd
  have h0 : Tiles p.built p.pool (p.group 0) (p.group d) := by
    rw [group_zero]
    exact hunit d hd
  have hshift := tiles_group_shift p i 0 d h0
  rw [Nat.add_zero] at hshift
  exact hshift

/-- 若 `∀ d < 5, Tiles p.built p.pool p.unit (p.group d)`，则所有层间 `p.built.K` 偏移对均成立。 -/
theorem tiles_group_K_of_pool_unit (p : Plan)
    (hunit : ∀ d < 5, Tiles p.built p.pool p.unit (p.group d)) :
    ∀ i d, d < 5 → Tiles p.built p.built.K (p.group i) (p.group (i + d)) := by
  intro i d hd
  exact tiles_mono_W p (pool_subset_K p) (tiles_group_pool_of_pool_unit p hunit i d hd)

/-- 通用规约：保持 `base` 与 `start`，仅用 `∀ d < 5, Tiles p.built p.pool p.unit (p.group d)`
    即可推出任意 `lag : ℕ` 的 `p.Compare lag`。 -/
theorem compare_of_pool_unit (p : Plan) (lag : ℕ)
    (hbase : Tiles p.built p.built.K p.head p.head)
    (hstart : ∀ i < 4, Tiles p.built p.built.K p.head (p.group i))
    (hunit : ∀ d < 5, Tiles p.built p.pool p.unit (p.group d)) :
    p.Compare lag :=
  { base := hbase
    start := hstart
    early := fun i _ d hd => tiles_group_K_of_pool_unit p hunit i d hd
    periodic := fun d hd => tiles_group_pool_of_pool_unit p hunit lag d hd }

/-- 特例 `lag = 1`：`base` 与四个 `start` 不变，仅用 `p.pool` 上的
    `∀ d < 5, Tiles p.built p.pool p.unit (p.group d)` 即可推出 `p.Compare 1`。 -/
theorem compare_one_of_pool_unit (p : Plan)
    (hbase : Tiles p.built p.built.K p.head p.head)
    (hstart : ∀ i < 4, Tiles p.built p.built.K p.head (p.group i))
    (hunit : ∀ d < 5, Tiles p.built p.pool p.unit (p.group d)) :
    p.Compare 1 :=
  compare_of_pool_unit p 1 hbase hstart hunit

/-- 由 `compare_one_of_pool_unit` 直接得到下界结论。 -/
theorem lower_of_pool_unit (p : Plan)
    (hbase : Tiles p.built p.built.K p.head p.head)
    (hstart : ∀ i < 4, Tiles p.built p.built.K p.head (p.group i))
    (hunit : ∀ d < 5, Tiles p.built p.pool p.unit (p.group d)) :
    Witnesses p.U ∧ (∀ u, Universal u → p.U ≤ u) :=
  p.lower_of Nat.one_pos (compare_one_of_pool_unit p hbase hstart hunit)

/-! ## 第三部分：`head` 与 `unit` 的 `Fin 8` 可枚举索引与覆盖 -/

/-- `p.head` 的 8 部件索引：
    `0`: `central`, `1`: `upper (-p.X)`, `2`: `lower (-p.X)`,
    `3`: `rz`, `4`: `rc`, `5`: `rb`, `6`: `rt`, `7`: `ru`。 -/
def headPart (p : Plan) : Fin 8 → Part
  | ⟨0, _⟩ => p.central
  | ⟨1, _⟩ => p.upper (-p.X)
  | ⟨2, _⟩ => p.lower (-p.X)
  | ⟨3, _⟩ => Plan.rz
  | ⟨4, _⟩ => p.rc
  | ⟨5, _⟩ => p.rb
  | ⟨6, _⟩ => p.rt
  | ⟨7, _⟩ => p.ru

/-- `p.unit` 的 8 部件索引：
    `0`: `turn`, `1`: `{p.topSite}`,
    `2`: `p.rep 1 '' p.upper p.H`, `3`: `p.rep 1 '' p.lower p.H`,
    `4`: `rw0`, `5`: `rp0`, `6`: `rr0`, `7`: `range p.extra`。 -/
def unitPart (p : Plan) : Fin 8 → Part
  | ⟨0, _⟩ => p.turn
  | ⟨1, _⟩ => {p.topSite}
  | ⟨2, _⟩ => p.rep 1 '' p.upper p.H
  | ⟨3, _⟩ => p.rep 1 '' p.lower p.H
  | ⟨4, _⟩ => p.rw0
  | ⟨5, _⟩ => p.rp0
  | ⟨6, _⟩ => p.rr0
  | ⟨7, _⟩ => range p.extra

/-- `p.head` 的每个部件均包含于 `p.head`。 -/
theorem headPart_subset_head (p : Plan) (a : Fin 8) : headPart p a ⊆ p.head := by
  intro x hx
  unfold Plan.head Plan.primary Plan.outer
  fin_cases a
  · exact Or.inl (Or.inl (Or.inl hx))
  · exact Or.inl (Or.inl (Or.inr hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr hx)))
  · exact Or.inr (Or.inl (Or.inr hx))
  · exact Or.inr (Or.inr hx)

/-- `p.unit` 的每个部件均包含于 `p.unit`。 -/
theorem unitPart_subset_unit (p : Plan) (b : Fin 8) : unitPart p b ⊆ p.unit := by
  intro x hx
  unfold Plan.unit Plan.second Plan.inner
  fin_cases b
  · exact Or.inl (Or.inl (Or.inl hx))
  · exact Or.inl (Or.inl (Or.inr hx))
  · obtain ⟨y, hy, rfl⟩ := hx
    exact Or.inl (Or.inr ⟨y, Or.inl hy, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := hx
    exact Or.inl (Or.inr ⟨y, Or.inr hy, rfl⟩)
  · exact Or.inr (Or.inl (Or.inl (Or.inl hx)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr hx)))
  · exact Or.inr (Or.inl (Or.inr hx))
  · exact Or.inr (Or.inr hx)

/-- `p.head` 成员覆盖刻画。 -/
theorem mem_head_iff (p : Plan) (x : Site) :
    x ∈ p.head ↔ ∃ a : Fin 8, x ∈ headPart p a := by
  constructor
  · intro hx
    unfold Plan.head Plan.primary Plan.outer at hx
    rcases hx with ((h0 | h1) | h2) | ((((h3 | h4) | h5) | h6) | h7)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
  · rintro ⟨a, ha⟩
    exact headPart_subset_head p a ha

/-- `p.unit` 成员覆盖刻画。 -/
theorem mem_unit_iff (p : Plan) (x : Site) :
    x ∈ p.unit ↔ ∃ b : Fin 8, x ∈ unitPart p b := by
  constructor
  · intro hx
    unfold Plan.unit Plan.second Plan.inner at hx
    rcases hx with ((h0 | h1) | h23) | (((h4 | h5) | h6) | h7)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · obtain ⟨y, hy | hy, rfl⟩ := h23
      · exact ⟨2, ⟨y, hy, rfl⟩⟩
      · exact ⟨3, ⟨y, hy, rfl⟩⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
  · rintro ⟨b, hb⟩
    exact unitPart_subset_unit p b hb

/-- `p.head` 等于 8 个 `headPart` 之并。 -/
theorem head_eq_iUnion (p : Plan) : p.head = ⋃ a : Fin 8, headPart p a := by
  ext x
  rw [mem_head_iff, mem_iUnion]

/-- `p.unit` 等于 8 个 `unitPart` 之并。 -/
theorem unit_eq_iUnion (p : Plan) : p.unit = ⋃ b : Fin 8, unitPart p b := by
  ext x
  rw [mem_unit_iff, mem_iUnion]

/-- 第 `j` 层 `p.group j` 等于 8 个复制部件 `p.rep j '' unitPart p b` 之并。 -/
theorem group_eq_iUnion (p : Plan) (j : ℕ) :
    p.group j = ⋃ b : Fin 8, p.rep j '' unitPart p b := by
  unfold Plan.group
  rw [unit_eq_iUnion, image_iUnion]

/-- `p.group j` 成员覆盖刻画。 -/
theorem mem_group_iff (p : Plan) (j : ℕ) (x : Site) :
    x ∈ p.group j ↔ ∃ b : Fin 8, x ∈ p.rep j '' unitPart p b := by
  rw [group_eq_iUnion, mem_iUnion]

/-- 每个复制部件均包含于对应 `p.group j`。 -/
theorem rep_unitPart_subset_group (p : Plan) (j : ℕ) (b : Fin 8) :
    p.rep j '' unitPart p b ⊆ p.group j := by
  intro x hx
  exact (mem_group_iff p j x).mpr ⟨b, hx⟩

/-- `unitPart p b` 的平面投影包含于 `p.pool`。 -/
theorem ground_unitPart_subset_pool (p : Plan) (b : Fin 8) :
    ground (unitPart p b) ⊆ p.pool := by
  rintro _ ⟨x, hx, rfl⟩
  have hxu : x ∈ p.group 0 := by
    rw [group_zero]
    exact unitPart_subset_unit p b hx
  exact ground_group_subset_pool p 0 ⟨x, hxu, rfl⟩

/-- `p.rep j '' unitPart p b` 的平面投影包含于 `p.pool`。 -/
theorem ground_rep_unitPart_subset_pool (p : Plan) (j : ℕ) (b : Fin 8) :
    ground (p.rep j '' unitPart p b) ⊆ p.pool := by
  rintro _ ⟨x, hx, rfl⟩
  exact ground_group_subset_pool p j ⟨x, rep_unitPart_subset_group p j b hx, rfl⟩

/-! ## 第四部分：无序对归约与有限 `Tiles` 展开回 `Compare` -/

/-- `base` 展开为 `Fin 8 × Fin 8` 全对等价。 -/
theorem base_iff_parts (p : Plan) (W : Set P) :
    Tiles p.built W p.head p.head ↔
      ∀ a b : Fin 8, Tiles p.built W (headPart p a) (headPart p b) := by
  rw [head_eq_iUnion]
  exact tiles_iUnion_iff (headPart p) (headPart p)

/-- `base` 仅需无序对（含对角 `a ≤ b`，共 36 对）检查。 -/
theorem base_iff_unordered (p : Plan) (W : Set P) :
    Tiles p.built W p.head p.head ↔
      ∀ a b : Fin 8, a ≤ b → Tiles p.built W (headPart p a) (headPart p b) := by
  rw [head_eq_iUnion]
  exact tiles_iUnion_self_iff_le (headPart p)

/-- 由 `headPart` 无序对（含对角）推出 `base`。 -/
theorem base_of_unordered (p : Plan)
    (h : ∀ a b : Fin 8, a ≤ b → Tiles p.built p.built.K (headPart p a) (headPart p b)) :
    Tiles p.built p.built.K p.head p.head :=
  (base_iff_unordered p p.built.K).mpr h

/-- `start` 单层展开为 `Fin 8 × Fin 8` 等价。 -/
theorem start_iff_parts (p : Plan) (W : Set P) (i : ℕ) :
    Tiles p.built W p.head (p.group i) ↔
      ∀ a b : Fin 8, Tiles p.built W (headPart p a) (p.rep i '' unitPart p b) := by
  rw [head_eq_iUnion, group_eq_iUnion]
  exact tiles_iUnion_iff (headPart p) (fun b => p.rep i '' unitPart p b)

/-- `start` 四层整体展开为 `Fin 8 × Fin 8` 等价。 -/
theorem start_all_iff_parts (p : Plan) (W : Set P) :
    (∀ i < 4, Tiles p.built W p.head (p.group i)) ↔
      ∀ i < 4, ∀ a b : Fin 8, Tiles p.built W (headPart p a) (p.rep i '' unitPart p b) := by
  constructor
  · intro h i hi
    exact (start_iff_parts p W i).mp (h i hi)
  · intro h i hi
    exact (start_iff_parts p W i).mpr (h i hi)

/-- `p.unit` 对自身仅需无序对（含对角 `a ≤ b`）检查。 -/
theorem unit_self_iff_unordered (p : Plan) (W : Set P) :
    Tiles p.built W p.unit p.unit ↔
      ∀ a b : Fin 8, a ≤ b → Tiles p.built W (unitPart p a) (unitPart p b) := by
  rw [unit_eq_iUnion]
  exact tiles_iUnion_self_iff_le (unitPart p)

/-- 由 `unitPart` 无序对（含对角）推出 `Tiles p.built W p.unit p.unit`。 -/
theorem unit_self_of_unordered (p : Plan) (W : Set P)
    (h : ∀ a b : Fin 8, a ≤ b → Tiles p.built W (unitPart p a) (unitPart p b)) :
    Tiles p.built W p.unit p.unit :=
  (unit_self_iff_unordered p W).mpr h

/-- `p.group i` 对自身仅需无序对（含对角 `a ≤ b`）检查。 -/
theorem group_self_iff_unordered (p : Plan) (W : Set P) (i : ℕ) :
    Tiles p.built W (p.group i) (p.group i) ↔
      ∀ a b : Fin 8, a ≤ b →
        Tiles p.built W (p.rep i '' unitPart p a) (p.rep i '' unitPart p b) := by
  rw [group_eq_iUnion]
  exact tiles_iUnion_self_iff_le (fun b => p.rep i '' unitPart p b)

/-- 任意两层 `p.group i` 与 `p.group j` 展开为 `Fin 8 × Fin 8` 等价。 -/
theorem group_pair_iff_parts (p : Plan) (W : Set P) (i j : ℕ) :
    Tiles p.built W (p.group i) (p.group j) ↔
      ∀ a b : Fin 8, Tiles p.built W (p.rep i '' unitPart p a) (p.rep j '' unitPart p b) := by
  rw [group_eq_iUnion, group_eq_iUnion]
  exact tiles_iUnion_iff (fun a => p.rep i '' unitPart p a) (fun b => p.rep j '' unitPart p b)

/-- `p.unit` 与 `p.group d` 展开为 `Fin 8 × Fin 8` 等价。 -/
theorem unit_group_iff_parts (p : Plan) (W : Set P) (d : ℕ) :
    Tiles p.built W p.unit (p.group d) ↔
      ∀ a b : Fin 8, Tiles p.built W (unitPart p a) (p.rep d '' unitPart p b) := by
  rw [unit_eq_iUnion, group_eq_iUnion]
  exact tiles_iUnion_iff (unitPart p) (fun b => p.rep d '' unitPart p b)

/-- `∀ d < 5, Tiles p.built W p.unit (p.group d)` 拆分 `d = 0`（无序对）与 `1 ≤ d < 5`（全对）。 -/
theorem unit_all_iff_split (p : Plan) (W : Set P) :
    (∀ d < 5, Tiles p.built W p.unit (p.group d)) ↔
      (∀ a b : Fin 8, a ≤ b → Tiles p.built W (unitPart p a) (unitPart p b)) ∧
      (∀ d, 1 ≤ d → d < 5 → ∀ a b : Fin 8,
        Tiles p.built W (unitPart p a) (p.rep d '' unitPart p b)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by decide)
      rw [group_zero] at h0
      exact (unit_self_iff_unordered p W).mp h0
    · intro d _ hd
      exact (unit_group_iff_parts p W d).mp (h d hd)
  · rintro ⟨hself, hshift⟩ d hd
    cases d with
    | zero =>
      rw [group_zero]
      exact (unit_self_iff_unordered p W).mpr hself
    | succ m =>
      exact (unit_group_iff_parts p W (m + 1)).mpr (hshift (m + 1) (Nat.succ_pos m) hd)

/-- `periodic`（任意 `lag : ℕ`）无损拆分为 `d = 0`（无序对）与 `1 ≤ d < 5`（全对）。 -/
theorem periodic_iff_split (p : Plan) (lag : ℕ) :
    (∀ d < 5, Tiles p.built p.pool (p.group lag) (p.group (lag + d))) ↔
      (∀ a b : Fin 8, a ≤ b →
        Tiles p.built p.pool (p.rep lag '' unitPart p a) (p.rep lag '' unitPart p b)) ∧
      (∀ d, 1 ≤ d → d < 5 → ∀ a b : Fin 8,
        Tiles p.built p.pool (p.rep lag '' unitPart p a) (p.rep (lag + d) '' unitPart p b)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by decide)
      rw [Nat.add_zero] at h0
      exact (group_self_iff_unordered p p.pool lag).mp h0
    · intro d _ hd
      exact (group_pair_iff_parts p p.pool lag (lag + d)).mp (h d hd)
  · rintro ⟨hself, hshift⟩ d hd
    cases d with
    | zero =>
      rw [Nat.add_zero]
      exact (group_self_iff_unordered p p.pool lag).mpr hself
    | succ m =>
      exact (group_pair_iff_parts p p.pool lag (lag + (m + 1))).mpr
        (hshift (m + 1) (Nat.succ_pos m) hd)

/-- 局部平移辅助：将第 `0` 层 `p.pool` 上的任意 `unitPart` 自对平移至任意层 `lag`。 -/
theorem periodic_self_part_of_unit_part (p : Plan) (lag : ℕ) (a b : Fin 8)
    (h : Tiles p.built p.pool (unitPart p a) (unitPart p b)) :
    Tiles p.built p.pool (p.rep lag '' unitPart p a) (p.rep lag '' unitPart p b) :=
  tiles_rep_transfer_pool p lag h
    (ground_unitPart_subset_pool p a) (ground_unitPart_subset_pool p b)

/-- 局部平移辅助：将第 `0` 层 `p.pool` 上的任意 `unitPart` 偏移对平移至任意层 `lag`。 -/
theorem periodic_part_of_unit_part (p : Plan) (lag d : ℕ) (a b : Fin 8)
    (h : Tiles p.built p.pool (unitPart p a) (p.rep d '' unitPart p b)) :
    Tiles p.built p.pool (p.rep lag '' unitPart p a) (p.rep (lag + d) '' unitPart p b) := by
  have h1 := tiles_rep_transfer_pool p lag h
    (ground_unitPart_subset_pool p a) (ground_rep_unitPart_subset_pool p d b)
  rwa [rep_image_rep] at h1

/-! ## 第五部分：打包的有限规约接口 -/

/-- `Fin 8` 有序对中满足 `a ≤ b` 的无序对（含对角）恰有 36 对。 -/
theorem fin8_unordered_card :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun x => x.1 ≤ x.2)).card = 36 := by
  decide

/-- 强规约接口：全部展开至 `Fin 8` 部件，且 `unit` 仅用 `p.pool`，
    `base` 与 `unitSelf` 仅检查无序对（含对角）。 -/
structure PoolUnitReduced (p : Plan) : Prop where
  base : ∀ a b : Fin 8, a ≤ b → Tiles p.built p.built.K (headPart p a) (headPart p b)
  start : ∀ i < 4, ∀ a b : Fin 8,
    Tiles p.built p.built.K (headPart p a) (p.rep i '' unitPart p b)
  unitSelf : ∀ a b : Fin 8, a ≤ b → Tiles p.built p.pool (unitPart p a) (unitPart p b)
  unitShift : ∀ d, 1 ≤ d → d < 5 → ∀ a b : Fin 8,
    Tiles p.built p.pool (unitPart p a) (p.rep d '' unitPart p b)

/-- `PoolUnitReduced` 推出任意 `lag : ℕ` 的 `p.Compare lag`。 -/
theorem PoolUnitReduced.toCompare {p : Plan} (h : PoolUnitReduced p) (lag : ℕ) :
    p.Compare lag :=
  compare_of_pool_unit p lag
    (base_of_unordered p h.base)
    ((start_all_iff_parts p p.built.K).mpr h.start)
    ((unit_all_iff_split p p.pool).mpr ⟨h.unitSelf, h.unitShift⟩)

/-- `PoolUnitReduced` 推出 `p.Compare 1`。 -/
theorem PoolUnitReduced.toCompareOne {p : Plan} (h : PoolUnitReduced p) :
    p.Compare 1 :=
  h.toCompare 1

/-- `PoolUnitReduced` 直接推出下界结论。 -/
theorem PoolUnitReduced.lower_of {p : Plan} (h : PoolUnitReduced p) :
    Witnesses p.U ∧ (∀ u, Universal u → p.U ≤ u) :=
  p.lower_of Nat.one_pos h.toCompareOne

/-- 混合无损接口：保留 `base`、`start`、`early`（`p.built.K`），仅将 `periodic`
    在 `p.pool` 上无损分解至 `Fin 8` 部件（`d = 0` 用无序对）。 -/
structure Compare1SplitPeriodic (p : Plan) : Prop where
  base : Tiles p.built p.built.K p.head p.head
  start : ∀ i < 4, Tiles p.built p.built.K p.head (p.group i)
  early : ∀ d < 5, Tiles p.built p.built.K p.unit (p.group d)
  periodicSelf : ∀ a b : Fin 8, a ≤ b →
    Tiles p.built p.pool (p.rep 1 '' unitPart p a) (p.rep 1 '' unitPart p b)
  periodicShift : ∀ d, 1 ≤ d → d < 5 → ∀ a b : Fin 8,
    Tiles p.built p.pool (p.rep 1 '' unitPart p a) (p.rep (1 + d) '' unitPart p b)

/-- `Compare1SplitPeriodic` 展开回 `p.Compare 1`。 -/
theorem Compare1SplitPeriodic.toCompareOne {p : Plan} (h : Compare1SplitPeriodic p) :
    p.Compare 1 :=
  { base := h.base
    start := h.start
    early := fun i hi d hd => by
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      rw [group_zero, Nat.zero_add]
      exact h.early d hd
    periodic := (periodic_iff_split p 1).mpr ⟨h.periodicSelf, h.periodicShift⟩ }

/-- `p.Compare 1` 无损拆解为 `Compare1SplitPeriodic`。 -/
theorem Compare1SplitPeriodic.ofCompareOne {p : Plan} (h : p.Compare 1) :
    Compare1SplitPeriodic p :=
  { base := h.base
    start := h.start
    early := fun d hd => by
      have he := h.early 0 Nat.one_pos d hd
      rw [group_zero, Nat.zero_add] at he
      exact he
    periodicSelf := ((periodic_iff_split p 1).mp h.periodic).1
    periodicShift := ((periodic_iff_split p 1).mp h.periodic).2 }

/-- `Compare1SplitPeriodic p` 与 `p.Compare 1` 完全等价（无损分解）。 -/
theorem compare1SplitPeriodic_iff (p : Plan) :
    Compare1SplitPeriodic p ↔ p.Compare 1 :=
  ⟨Compare1SplitPeriodic.toCompareOne, Compare1SplitPeriodic.ofCompareOne⟩

/-- 全量无损接口：当本层 `p.pool` 守卫不足时，保留 `early` 使用 `p.built.K`，
    并将 `base`、`start`、`early`、`periodic` 全部无损分解至 `Fin 8` 部件，
    其中 `base`、`earlySelf`、`periodicSelf` 均只需无序对（含对角）。 -/
structure SplitCompare1 (p : Plan) : Prop where
  base : ∀ a b : Fin 8, a ≤ b → Tiles p.built p.built.K (headPart p a) (headPart p b)
  start : ∀ i < 4, ∀ a b : Fin 8,
    Tiles p.built p.built.K (headPart p a) (p.rep i '' unitPart p b)
  earlySelf : ∀ a b : Fin 8, a ≤ b →
    Tiles p.built p.built.K (unitPart p a) (unitPart p b)
  earlyShift : ∀ d, 1 ≤ d → d < 5 → ∀ a b : Fin 8,
    Tiles p.built p.built.K (unitPart p a) (p.rep d '' unitPart p b)
  periodicSelf : ∀ a b : Fin 8, a ≤ b →
    Tiles p.built p.pool (p.rep 1 '' unitPart p a) (p.rep 1 '' unitPart p b)
  periodicShift : ∀ d, 1 ≤ d → d < 5 → ∀ a b : Fin 8,
    Tiles p.built p.pool (p.rep 1 '' unitPart p a) (p.rep (1 + d) '' unitPart p b)

/-- `SplitCompare1` 展开回 `p.Compare 1`。 -/
theorem SplitCompare1.toCompareOne {p : Plan} (h : SplitCompare1 p) :
    p.Compare 1 :=
  Compare1SplitPeriodic.toCompareOne
    { base := base_of_unordered p h.base
      start := (start_all_iff_parts p p.built.K).mpr h.start
      early := (unit_all_iff_split p p.built.K).mpr ⟨h.earlySelf, h.earlyShift⟩
      periodicSelf := h.periodicSelf
      periodicShift := h.periodicShift }

/-- `p.Compare 1` 无损拆解为 `SplitCompare1`。 -/
theorem SplitCompare1.ofCompareOne {p : Plan} (h : p.Compare 1) :
    SplitCompare1 p := by
  have hm := Compare1SplitPeriodic.ofCompareOne h
  have he := (unit_all_iff_split p p.built.K).mp hm.early
  exact
    { base := (base_iff_unordered p p.built.K).mp hm.base
      start := (start_all_iff_parts p p.built.K).mp hm.start
      earlySelf := he.1
      earlyShift := he.2
      periodicSelf := hm.periodicSelf
      periodicShift := hm.periodicShift }

/-- `SplitCompare1 p` 与 `p.Compare 1` 完全等价（无损分解）。 -/
theorem splitCompare1_iff (p : Plan) :
    SplitCompare1 p ↔ p.Compare 1 :=
  ⟨SplitCompare1.toCompareOne, SplitCompare1.ofCompareOne⟩

/-- `PoolUnitReduced` 严格强于 `SplitCompare1`。 -/
theorem PoolUnitReduced.toSplitCompare1 {p : Plan} (h : PoolUnitReduced p) :
    SplitCompare1 p :=
  SplitCompare1.ofCompareOne h.toCompareOne

/-- `SplitCompare1` 直接推出下界结论。 -/
theorem SplitCompare1.lower_of {p : Plan} (h : SplitCompare1 p) :
    Witnesses p.U ∧ (∀ u, Universal u → p.U ≤ u) :=
  p.lower_of Nat.one_pos h.toCompareOne

#print axioms agrees_symm
#print axioms tiles_symm
#print axioms tiles_iUnion_iff
#print axioms tiles_iUnion_self_iff_le
#print axioms group_zero
#print axioms rep_image_rep
#print axioms tiles_group_pool_of_pool_unit
#print axioms tiles_group_K_of_pool_unit
#print axioms compare_of_pool_unit
#print axioms compare_one_of_pool_unit
#print axioms lower_of_pool_unit
#print axioms headPart_subset_head
#print axioms unitPart_subset_unit
#print axioms mem_head_iff
#print axioms mem_unit_iff
#print axioms head_eq_iUnion
#print axioms unit_eq_iUnion
#print axioms group_eq_iUnion
#print axioms ground_unitPart_subset_pool
#print axioms ground_rep_unitPart_subset_pool
#print axioms base_iff_unordered
#print axioms start_all_iff_parts
#print axioms unit_self_iff_unordered
#print axioms group_self_iff_unordered
#print axioms unit_all_iff_split
#print axioms periodic_iff_split
#print axioms periodic_self_part_of_unit_part
#print axioms periodic_part_of_unit_part
#print axioms fin8_unordered_card
#print axioms PoolUnitReduced.toCompare
#print axioms PoolUnitReduced.toCompareOne
#print axioms PoolUnitReduced.lower_of
#print axioms Compare1SplitPeriodic.toCompareOne
#print axioms Compare1SplitPeriodic.ofCompareOne
#print axioms compare1SplitPeriodic_iff
#print axioms SplitCompare1.toCompareOne
#print axioms SplitCompare1.ofCompareOne
#print axioms splitCompare1_iff
#print axioms PoolUnitReduced.toSplitCompare1
#print axioms SplitCompare1.lower_of

end
end DT.Lean24M
