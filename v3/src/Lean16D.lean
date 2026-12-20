import Lean15A
import Lean15D
import UpperRedTeam

/-!
# Lean16D：严格链（`StrictRunSync`）到整链 `SatDisk` 列表的归纳装配与饱和上界望远镜对接

本模块在独立命名空间 `DT.Lean16D` 下，联合只读复用 `Lean15A`（同步归纳关系 `StrictRunSync` /
`StrictTailSync` / `BoundDisk`）、`Lean15D`（单圆 `SatDisk` 构造、虚拟门角参数、同号插值域、
换号接触与相邻门接缝 `gate_seam_match`）与 `UpperRedTeam`（`SatDisk` 与
`potential_telescope_upper_bound`），完成以下形式化工作：

1. **通用首尾虚拟门 `SatDisk` 构造**（`satDiskFirstGen` / `satDiskLastGen`）：
   将 `Lean15D.satDiskFirst` / `satDiskLast` 推广到任意门符号对 `(σ_in, σ_out)`（同号时按 `rfl`
   精确等于 `Lean15D` 原定义），证齐全部几何字段与两端虚拟门 `b = π, y_in = -1` / `a = 0, y_out = 1`；
2. **整条 `StrictRunSync` 的 `SatDisk` 列表构造与逐项绑定**（`buildSatDisks`）：
   由 `StrictRunSync L ss R bs` 与门符号序列 `σ : ℕ → Bool`（第 `0` 号为左虚拟门，第 `j` 号为
   `bs[j-1].outGate = bs[j].inGate`，第 `N` 号为右虚拟门）确定性地装配 `ds : List SatDisk`，并证毕：
   - 首盘与 `satDiskFirstGen` 精确相等、末盘与 `satDiskLastGen` 精确相等、内部盘与
     `Lean15D.satDiskInterior` 精确相等；
   - **两端虚拟门**半角（`b = π` / `a = 0`）、极限高度（`y_in = -1` / `y_out = 1`）、相位范围、
     水平端距 `dx_start = bs[0].x - L` / `dx_end = R - bs[N-1].x` 及 `Z_inv`；
   - 全链所有内部盘满足 `0 < r, 0 < a < b < π, |g_in|, |g_out| < π/2, |y_in|, |y_out| < 1` 与
     `Z_inv` 公式；
   - 全链所有内部接缝自动满足 `r₁ sin a₁ = r₂ sin b₂ > 0, g₁ = g₂, y₁ = y₂, a₁ < b₂` 与
     `(r₁ cos a₁ - r₂ cos b₂) cos g₁ = bs[i+1].x - bs[i].x`；
   - 精确水平跨度望远镜恒等式 `dx_start + dx_mid + dx_end = R - L`；
   - 精确平均轨长等式 `cost = ∑ r_j (b_j - a_j) = ∑ (s_j.rail true + s_j.rail false) / 2` 与
     无条件路径界 `price ss ≤ cost`；
3. **对接 `UpperRedTeam.potential_telescope_upper_bound`**：
   - `strictRunSync_mean_cost_le_U_mul_span` 与 `strictRunSync_price_le_U_mul_span`：自动放电全部
     几何、接缝、首尾虚拟门与跨度求和前提，**仅**显式保留局部势函数不等式 `(i)` 与盘内条件
     `hdisk`；
   - `strictRunSync_saturated_upper_bound`：进一步显式引入**饱和平衡条件**
     `diskBalanceResidual = 0`（及两端虚拟门同号），由 `Lean15D` 自动放电同号开区间插值域
     `|g(t)| < π/2, |y(t)| < 1`、`Z_inv` 守恒及换号接触角 `α ∈ (0, b)` / `a ≤ α` / `λ > 0`
     存在性，**仅**显式保留势函数单调性条件 `(i)`、`(ii)`、`(iii)`；
   - `strictRun_saturated_upper_bound` 与 `strictRun_not_excess`：从原始 `StrictRun L ss R` 出发，
     直接对接 `Strict.reduce_strict` 的矛盾形式 `¬ (U * (R - L) < price ss)`；
4. **负测试与非平凡实证**：
   - 构造显式双盘 `StrictRunSync` 实例，核验 `dx_start + dx_mid + dx_end = R - L` 在非退化多盘链上
     严格成立（非空和）；
   - 构造反例表明缺失盘间势函数条件 `(i)`（`K(b_{i+1}, g, y) ≤ K(a_i, g, y)`）时，即使全部几何、
     接缝、首尾虚拟门、平衡与同号条件成立，望远镜上界 `cost ≤ U * (R - L)` 仍可严格失效。

未证条件与外部依赖说明：本模块**不**证明论文 Proposition `sat`（平衡饱和符号序列 `σ` 与
`diskBalanceResidual = 0` 的存在性），也**不**证明势函数 `K` 的局部不等式 `(i)/(ii)/(iii)`；
它们全部作为显式定理前提保留。
-/

namespace DT.Lean16D

open Real
open DT.Ladder
open DT.Ladder.Lean15A
open DT.Lean15D
open DT.UpperRedTeam
open DelaunayLean.ExactUpper

noncomputable section

/-! ## 1. 通用首尾虚拟门 `SatDisk` 构造与字段定理 -/

/-- 首盘（左虚拟门 `resetLeft`，出口为 `SplitGate`）对任意符号对 `(σ_in, σ_out)` 的 `SatDisk` 构造。 -/
def satDiskFirstGen (σ_in σ_out : Bool) {p q : Sites} (d : DiskData p q)
    (hq : SplitGate q) : SatDisk where
  r := d.resetLeft.r
  b := halfIn d.resetLeft
  a := halfOut d.resetLeft
  g_in := gIn σ_in d.resetLeft
  g_out := gOut σ_out d.resetLeft
  y_in := -1
  y_out := yOut σ_out d.resetLeft
  hr := (split_stop_angle_bounds d hq σ_out).1

/-- 末盘（入口为 `SplitGate`，右虚拟门 `resetRight`）对任意符号对 `(σ_in, σ_out)` 的 `SatDisk` 构造。 -/
def satDiskLastGen (σ_in σ_out : Bool) {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) : SatDisk where
  r := d.resetRight.r
  b := halfIn d.resetRight
  a := halfOut d.resetRight
  g_in := gIn σ_in d.resetRight
  g_out := gOut σ_out d.resetRight
  y_in := yIn σ_in d.resetRight
  y_out := 1
  hr := (split_start_angle_bounds d hp σ_in).1

@[simp] theorem satDiskFirstGen_same_eq (σ : Bool) {p q : Sites} (d : DiskData p q)
    (hq : SplitGate q) :
    satDiskFirstGen σ σ d hq = satDiskFirst σ d hq := rfl

@[simp] theorem satDiskLastGen_same_eq (σ : Bool) {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) :
    satDiskLastGen σ σ d hp = satDiskLast σ d hp := rfl

/-- 通用首盘 `satDiskFirstGen` 的全部几何字段与左虚拟门性质。 -/
theorem satDiskFirstGen_fields (σ_in σ_out : Bool) {p q : Sites} (d : DiskData p q)
    (hq : SplitGate q) :
    let s := satDiskFirstGen σ_in σ_out d hq
    0 < s.r ∧ s.b = π ∧ 0 < s.a ∧ s.a < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    s.y_in = -1 ∧ |s.y_out| < 1 ∧
    s.r * cos s.g_in = d.x - d.leftX ∧
    s.r * sin s.a = toll q / 2 ∧
    s.r * (s.b - s.a) = (d.resetLeft.cost.rail true + d.resetLeft.cost.rail false) / 2 ∧
    Z_inv s.b s.g_in s.y_in = signVal σ_in * cos d.a ∧
    Z_inv s.a s.g_out s.y_out = signVal σ_out * cos d.a := by
  have hv := virtual_left_angles d hq σ_in
  have ha := split_stop_angle_bounds d.resetLeft hq σ_out
  refine ⟨hv.1, hv.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1,
    rfl, ha.2.2.2.2.2.2.2.2.2.2.2.2,
    hv.2.2.2.2.2.2.2.2.2.1, (half_toll_stop d.resetLeft).symm,
    (rail_costs_eq_mean_pm_d d.resetLeft).2.2.1.symm,
    hv.2.2.2.2.2.2.2.2.2.2.2, Z_inv_stop_eq d.resetLeft hq σ_out⟩

/-- 通用末盘 `satDiskLastGen` 的全部几何字段与右虚拟门性质。 -/
theorem satDiskLastGen_fields (σ_in σ_out : Bool) {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) :
    let s := satDiskLastGen σ_in σ_out d hp
    0 < s.r ∧ s.a = 0 ∧ 0 < s.b ∧ s.b < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    |s.y_in| < 1 ∧ s.y_out = 1 ∧
    s.r * cos s.g_out = d.rightX - d.x ∧
    s.r * sin s.b = toll p / 2 ∧
    s.r * (s.b - s.a) = (d.resetRight.cost.rail true + d.resetRight.cost.rail false) / 2 ∧
    Z_inv s.b s.g_in s.y_in = signVal σ_in * cos d.a ∧
    Z_inv s.a s.g_out s.y_out = signVal σ_out * cos d.a := by
  have hv := virtual_right_angles d hp σ_out
  have hb := split_start_angle_bounds d.resetRight hp σ_in
  refine ⟨hv.1, hv.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.2, rfl,
    hv.2.2.2.2.2.2.2.2.2.1, (half_toll_start d.resetRight).symm,
    (rail_costs_eq_mean_pm_d d.resetRight).2.2.1.symm,
    Z_inv_start_eq d.resetRight hp σ_in, hv.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 2. `StrictTailSync` / `StrictRunSync` 端点结构与共享门接缝辅助引理 -/

/-- 从 `StrictTailSync` 提取末盘确为 `resetRight` 且入口门满足 `SplitGate`。 -/
theorem strictTailSync_last_is_resetRight {x R : ℝ} {p : Sites} {ss : List Step}
    {bs : List BoundDisk} (ht : StrictTailSync x p ss R bs) (hp : SplitGate p) :
    ∃ (p' q : Sites) (d : DiskData p' q),
      SplitGate p' ∧ atX p' < d.rightX ∧
      bs[bs.length - 1]'(Nat.sub_lt ht.nonempty (by omega)) =
        ⟨p', pole d.rightX, d.resetRight⟩ := by
  induction ht with
  | last d _ hrx =>
    exact ⟨_, _, d, hp, hrx, by simp⟩
  | @next _ _ _ _ _ bs' d _ hq _ htail ih =>
    have hne : 0 < bs'.length := htail.nonempty
    obtain ⟨p', q', d', hp', hrx', heq⟩ := ih hq
    refine ⟨p', q', d', hp', hrx', ?_⟩
    cases bs' with
    | nil => simp at hne
    | cons b rest => simpa using heq

/-- 从 `StrictRunSync` 提取首盘确为 `resetLeft` 且出口门满足 `SplitGate`。 -/
theorem strictRunSync_first_is_resetLeft {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∃ (p q : Sites) (d : DiskData p q),
      SplitGate q ∧ d.leftX < atX q ∧
      bs[0]'(by have := hs.two_le; omega) =
        ⟨pole d.leftX, q, d.resetLeft⟩ := by
  cases hs with
  | first d hq hlx _ =>
    exact ⟨_, _, d, hq, hlx, rfl⟩

/-- 从 `StrictRunSync` 提取末盘确为 `resetRight` 且入口门满足 `SplitGate`。 -/
theorem strictRunSync_last_is_resetRight {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∃ (p q : Sites) (d : DiskData p q),
      SplitGate p ∧ atX p < d.rightX ∧
      bs[bs.length - 1]'(by have := hs.two_le; omega) =
        ⟨p, pole d.rightX, d.resetRight⟩ := by
  cases hs with
  | @first _ _ q ss' bs' d hq _ htail =>
    have hne : 0 < bs'.length := htail.nonempty
    obtain ⟨p', q', d', hp', hrx', heq⟩ := strictTailSync_last_is_resetRight htail hq
    refine ⟨p', q', d', hp', hrx', ?_⟩
    cases bs' with
    | nil => simp at hne
    | cons b rest => simpa using heq

/-- 打包 `BoundDisk` 上的 `Lean15D.gate_seam_match`（自动消去依赖门等式）。 -/
private theorem gate_seam_boundDisk (σ : Bool) (b₁ b₂ : BoundDisk)
    (hsh : b₁.outGate = b₂.inGate) (hq : SplitGate b₁.outGate) (hx : b₁.x < b₂.x) :
    b₁.r * sin (halfOut b₁.d) = b₂.r * sin (halfIn b₂.d) ∧
    0 < b₁.r * sin (halfOut b₁.d) ∧
    phiOut b₁.d = phiIn b₂.d ∧
    gOut σ b₁.d = gIn σ b₂.d ∧
    yOut σ b₁.d = yIn σ b₂.d ∧
    (b₁.r * cos (halfOut b₁.d) - b₂.r * cos (halfIn b₂.d)) * cos (gOut σ b₁.d) = b₂.x - b₁.x ∧
    halfOut b₁.d < halfIn b₂.d := by
  rcases b₁ with ⟨p, q₁, d₁⟩
  rcases b₂ with ⟨q₂, z, d₂⟩
  dsimp only [BoundDisk.outGate, BoundDisk.inGate, BoundDisk.r, BoundDisk.x] at hsh hq hx ⊢
  subst hsh
  exact gate_seam_match σ d₁ d₂ hq hx

/-- 打包 `BoundDisk` 上的 `Lean15D.satDiskInterior_fields`。 -/
private theorem interior_fields_boundDisk (σ_in σ_out : Bool) (b : BoundDisk)
    (hp : SplitGate b.inGate) (hq : SplitGate b.outGate) (hx : b.inGate ≠ b.outGate) :
    let s := satDiskInterior σ_in σ_out b.d hq
    0 < s.r ∧ 0 < s.a ∧ s.a < s.b ∧ s.b < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    |s.y_in| < 1 ∧ |s.y_out| < 1 ∧
    s.r * sin s.b = toll b.inGate / 2 ∧
    s.r * sin s.a = toll b.outGate / 2 ∧
    s.r * (s.b - s.a) = (b.d.cost.rail true + b.d.cost.rail false) / 2 ∧
    Z_inv s.b s.g_in s.y_in = signVal σ_in * cos b.d.a ∧
    Z_inv s.a s.g_out s.y_out = signVal σ_out * cos b.d.a := by
  rcases b with ⟨p, q, d⟩
  exact satDiskInterior_fields σ_in σ_out d hp hq hx

/-- `range n` 上的望远镜差分求和。 -/
theorem sum_range_diff (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map (fun i => f (i + 1) - f i)).sum = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    ring

/-! ## 3. 无条件轨迹界：`price ss ≤ ∑ (rail true + rail false) / 2` -/

/-- 每一步 `advance` 均不超过同侧轨长累加。 -/
theorem finish_le_add_sum_rail (ss : List Step) (p : Pair) (i : Bool) :
    finish ss p i ≤ p i + (ss.map (fun s => s.rail i)).sum := by
  induction ss generalizing p with
  | nil => simp [finish]
  | cons s rest ih =>
    simp only [finish, List.map_cons, List.sum_cons]
    have h1 := ih (advance s p)
    have h2 : advance s p i ≤ p i + s.rail i := min_le_left _ _
    linarith

/-- 对任意步列表 `ss`，`price ss` 恒不超过每步平均轨长之和。 -/
theorem price_le_mean_sum (ss : List Step) :
    price ss ≤ (ss.map (fun s => (s.rail true + s.rail false) / 2)).sum := by
  have ht : finish ss (flat 0) true ≤ (ss.map (fun s => s.rail true)).sum := by
    simpa [flat] using finish_le_add_sum_rail ss (flat 0) true
  have hf : finish ss (flat 0) false ≤ (ss.map (fun s => s.rail false)).sum := by
    simpa [flat] using finish_le_add_sum_rail ss (flat 0) false
  have hsum : ∀ l : List Step,
      (l.map (fun s => (s.rail true + s.rail false) / 2)).sum =
      ((l.map (fun s => s.rail true)).sum + (l.map (fun s => s.rail false)).sum) / 2 := by
    intro l
    induction l with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hsum ss]
  have hp1 : price ss ≤ finish ss (flat 0) true := min_le_left _ _
  have hp2 : price ss ≤ finish ss (flat 0) false := min_le_right _ _
  linarith

/-! ## 4. 由 `StrictRunSync` 归纳装配整条 `SatDisk` 列表 -/

/-- 由 `StrictRunSync L ss R bs` 与门符号序列 `σ : ℕ → Bool` 确定性构造第 `j` 个圆盘的 `SatDisk`。
    - `j = 0`（首盘左虚拟门）：`y_in = -1`
    - `j + 1 = bs.length`（末盘右虚拟门）：`y_out = 1`
    - 其余（内部盘）：两端均为 `SplitGate` 的实际 `yIn` / `yOut`。 -/
def buildSatDiskAt (σ : ℕ → Bool) {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (j : ℕ) (hj : j < bs.length) : SatDisk :=
  let b := bs[j]
  { r := b.r
    b := halfIn b.d
    a := halfOut b.d
    g_in := gIn (σ j) b.d
    g_out := gOut (σ (j + 1)) b.d
    y_in := if j = 0 then -1 else yIn (σ j) b.d
    y_out := if j + 1 = bs.length then 1 else yOut (σ (j + 1)) b.d
    hr := (hs.geom_props.2.2.2.2.2.2.2.1 j hj).1 }

/-- 整条 `StrictRunSync` 对应的 `SatDisk` 列表（长度与 `bs` 及 `ss` 严格相等）。 -/
def buildSatDisks (σ : ℕ → Bool) {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) : List SatDisk :=
  List.ofFn (fun j : Fin bs.length => buildSatDiskAt σ hs j.val j.isLt)

@[simp] theorem buildSatDisks_length (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    (buildSatDisks σ hs).length = bs.length := by
  simp [buildSatDisks]

theorem buildSatDisks_ne_nil (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    buildSatDisks σ hs ≠ [] := by
  intro h
  have hl : (buildSatDisks σ hs).length = 0 := by rw [h]; rfl
  rw [buildSatDisks_length] at hl
  have := hs.two_le
  omega

@[simp] theorem buildSatDisks_getElem (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) (j : ℕ)
    (hj : j < (buildSatDisks σ hs).length) :
    (buildSatDisks σ hs)[j]'hj =
      buildSatDiskAt σ hs j (by simpa [buildSatDisks_length] using hj) := by
  simp [buildSatDisks]

/-- 首盘与 `satDiskFirstGen`（以及当 `σ 0 = σ 1` 时与 `Lean15D.satDiskFirst`）严格相等。 -/
theorem buildSatDisks_head_eq (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    ∃ (p q : Sites) (d : DiskData p q) (hq : SplitGate q),
      d.leftX = L ∧ d.x = (bs[0]'(by have := hs.two_le; omega)).x ∧
      bs[0]'(by have := hs.two_le; omega) = ⟨pole d.leftX, q, d.resetLeft⟩ ∧
      (buildSatDisks σ hs).head (buildSatDisks_ne_nil σ hs) =
        satDiskFirstGen (σ 0) (σ 1) d hq := by
  obtain ⟨p, q, d, hq, _, heq0⟩ := strictRunSync_first_is_resetLeft hs
  have hlx : d.leftX = L := by
    have h0 := hs.geom_props.2.2.2.1
    rw [heq0] at h0
    simpa [BoundDisk.leftX, DiskData.resetLeft, DiskData.leftX] using h0
  have hx : d.x = (bs[0]'(by have := hs.two_le; omega)).x := by
    rw [heq0]; rfl
  refine ⟨p, q, d, hq, hlx, hx, heq0, ?_⟩
  have htwo : 2 ≤ bs.length := hs.two_le
  rw [List.head_eq_getElem, buildSatDisks_getElem]
  unfold buildSatDiskAt satDiskFirstGen
  simp only [↓reduceIte, show ¬ (0 + 1 = bs.length) by omega]
  have hmk : ∀ (b₁ b₂ : BoundDisk) (hr1 : 0 < b₁.r) (hr2 : 0 < b₂.r), b₁ = b₂ →
      (⟨b₁.r, halfIn b₁.d, halfOut b₁.d, gIn (σ 0) b₁.d, gOut (σ 1) b₁.d,
        -1, yOut (σ 1) b₁.d, hr1⟩ : SatDisk) =
      ⟨b₂.r, halfIn b₂.d, halfOut b₂.d, gIn (σ 0) b₂.d, gOut (σ 1) b₂.d,
        -1, yOut (σ 1) b₂.d, hr2⟩ := by
    intro b₁ b₂ hr1 hr2 hb; subst hb; rfl
  exact hmk (bs[0]'(by omega)) ⟨pole d.leftX, q, d.resetLeft⟩
    (hs.geom_props.2.2.2.2.2.2.2.1 0 (by omega)).1
    (split_stop_angle_bounds d hq (σ 1)).1 heq0

/-- 末盘与 `satDiskLastGen`（以及当 `σ (N-1) = σ N` 时与 `Lean15D.satDiskLast`）严格相等。 -/
theorem buildSatDisks_getLast_eq (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    ∃ (p q : Sites) (d : DiskData p q) (hp : SplitGate p),
      d.rightX = R ∧ d.x = (bs[bs.length - 1]'(by have := hs.two_le; omega)).x ∧
      bs[bs.length - 1]'(by have := hs.two_le; omega) = ⟨p, pole d.rightX, d.resetRight⟩ ∧
      (buildSatDisks σ hs).getLast (buildSatDisks_ne_nil σ hs) =
        satDiskLastGen (σ (bs.length - 1)) (σ bs.length) d hp := by
  obtain ⟨p, q, d, hp, _, heqN⟩ := strictRunSync_last_is_resetRight hs
  have htwo : 2 ≤ bs.length := hs.two_le
  have hrx : d.rightX = R := by
    have hN := hs.geom_props.2.2.2.2.2.2.1
    rw [heqN] at hN
    simpa [BoundDisk.rightX, DiskData.resetRight, DiskData.rightX] using hN
  have hx : d.x = (bs[bs.length - 1]'(by omega)).x := by
    rw [heqN]; rfl
  refine ⟨p, q, d, hp, hrx, hx, heqN, ?_⟩
  rw [List.getLast_eq_getElem]
  have hidx : (buildSatDisks σ hs).length - 1 = bs.length - 1 := by
    simp [buildSatDisks_length]
  simp only [hidx, buildSatDisks_getElem]
  unfold buildSatDiskAt satDiskLastGen
  have hne0 : ¬ (bs.length - 1 = 0) := by omega
  have heq_len : bs.length - 1 + 1 = bs.length := by omega
  simp only [hne0, heq_len, ↓reduceIte]
  have hmk : ∀ (b₁ b₂ : BoundDisk) (hr1 : 0 < b₁.r) (hr2 : 0 < b₂.r), b₁ = b₂ →
      (⟨b₁.r, halfIn b₁.d, halfOut b₁.d, gIn (σ (bs.length - 1)) b₁.d, gOut (σ bs.length) b₁.d,
        yIn (σ (bs.length - 1)) b₁.d, 1, hr1⟩ : SatDisk) =
      ⟨b₂.r, halfIn b₂.d, halfOut b₂.d, gIn (σ (bs.length - 1)) b₂.d, gOut (σ bs.length) b₂.d,
        yIn (σ (bs.length - 1)) b₂.d, 1, hr2⟩ := by
    intro b₁ b₂ hr1 hr2 hb; subst hb; rfl
  exact hmk (bs[bs.length - 1]'(by omega)) ⟨p, pole d.rightX, d.resetRight⟩
    (hs.geom_props.2.2.2.2.2.2.2.1 (bs.length - 1) (by omega)).1
    (split_start_angle_bounds d hp (σ (bs.length - 1))).1 heqN

/-- 内部盘 `0 < j < bs.length - 1` 精确等于 `Lean15D.satDiskInterior`。 -/
theorem buildSatDisks_interior_eq (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs)
    (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < bs.length) :
    let hq : SplitGate bs[j].outGate := (hs.geom_props.2.2.2.2.2.2.2.2.1 j hj1).2.1
    (buildSatDisks σ hs)[j]'(by rw [buildSatDisks_length]; omega) =
      satDiskInterior (σ j) (σ (j + 1)) bs[j].d hq := by
  intro hq
  rw [buildSatDisks_getElem]
  unfold buildSatDiskAt satDiskInterior
  have hne0 : ¬ (j = 0) := by omega
  have hneN : ¬ (j + 1 = bs.length) := by omega
  simp only [hne0, hneN, ↓reduceIte]
  rfl

/-! ## 5. 整链虚拟门、内部字段、接缝、跨度与平均轨长定理 -/

/-- 首盘（左虚拟门）全部几何字段与 `dx_start = bs[0].x - L`。 -/
theorem buildSatDisks_start_fields (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    let s := (buildSatDisks σ hs).head (buildSatDisks_ne_nil σ hs)
    0 < s.r ∧ s.b = π ∧ 0 < s.a ∧ s.a < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    s.y_in = -1 ∧ |s.y_out| < 1 ∧
    s.r * cos s.g_in = (bs[0]'(by have := hs.two_le; omega)).x - L ∧
    Z_inv s.b s.g_in s.y_in = signVal (σ 0) * cos (bs[0]'(by have := hs.two_le; omega)).a ∧
    Z_inv s.a s.g_out s.y_out = signVal (σ 1) * cos (bs[0]'(by have := hs.two_le; omega)).a := by
  obtain ⟨p, q, d, hq, hlx, hx, heq0, hhead⟩ := buildSatDisks_head_eq σ hs
  have hf := satDiskFirstGen_fields (σ 0) (σ 1) d hq
  have ha0 : (bs[0]'(by have := hs.two_le; omega)).a = d.a := by rw [heq0]; rfl
  have hdx := hf.2.2.2.2.2.2.2.2.2.2.1
  rw [hlx, hx] at hdx
  have hZ1 := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZ2 := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← ha0] at hZ1 hZ2
  dsimp only
  rw [hhead]
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
    hdx, hZ1, hZ2⟩

/-- 末盘（右虚拟门）全部几何字段与 `dx_end = R - bs[N-1].x`。 -/
theorem buildSatDisks_end_fields (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    let s := (buildSatDisks σ hs).getLast (buildSatDisks_ne_nil σ hs)
    0 < s.r ∧ s.a = 0 ∧ 0 < s.b ∧ s.b < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    |s.y_in| < 1 ∧ s.y_out = 1 ∧
    s.r * cos s.g_out = R - (bs[bs.length - 1]'(by have := hs.two_le; omega)).x ∧
    Z_inv s.b s.g_in s.y_in =
      signVal (σ (bs.length - 1)) * cos (bs[bs.length - 1]'(by have := hs.two_le; omega)).a ∧
    Z_inv s.a s.g_out s.y_out =
      signVal (σ bs.length) * cos (bs[bs.length - 1]'(by have := hs.two_le; omega)).a := by
  obtain ⟨p, q, d, hp, hrx, hx, heqN, hlast⟩ := buildSatDisks_getLast_eq σ hs
  have hf := satDiskLastGen_fields (σ (bs.length - 1)) (σ bs.length) d hp
  have haN : (bs[bs.length - 1]'(by have := hs.two_le; omega)).a = d.a := by rw [heqN]; rfl
  have hdx := hf.2.2.2.2.2.2.2.2.2.2.1
  rw [hrx, hx] at hdx
  have hZ1 := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZ2 := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← haN] at hZ1 hZ2
  dsimp only
  rw [hlast]
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
    hdx, hZ1, hZ2⟩

/-- 任意内部门 `i`（`i + 1 < bs.length`）自动满足接缝全部几何条件与圆心水平差公式。 -/
theorem buildSatDisks_gate_seam (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs)
    (i : ℕ) (hi : i + 1 < (buildSatDisks σ hs).length) :
    let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
    let d₂ := (buildSatDisks σ hs)[i + 1]'hi
    have hi' : i + 1 < bs.length := by simpa [buildSatDisks_length] using hi
    d₁.r * sin d₁.a = d₂.r * sin d₂.b ∧
    0 < d₁.r * sin d₁.a ∧
    d₁.g_out = d₂.g_in ∧
    d₁.y_out = d₂.y_in ∧
    (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out =
      bs[i + 1].x - bs[i].x ∧
    d₁.a < d₂.b := by
  have hi' : i + 1 < bs.length := by simpa [buildSatDisks_length] using hi
  have hadj := hs.geom_props.2.2.2.2.2.2.2.2.1 i hi'
  have hseam := gate_seam_boundDisk (σ (i + 1)) bs[i] bs[i + 1] hadj.1 hadj.2.1 hadj.2.2.1
  dsimp only
  simp only [buildSatDisks_getElem, buildSatDiskAt]
  have hne1 : ¬ (i + 1 = bs.length) := by omega
  have hne2 : ¬ (i + 1 = 0) := by omega
  simp only [hne1, hne2, ↓reduceIte]
  exact ⟨hseam.1, hseam.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1,
    hseam.2.2.2.2.2.1, hseam.2.2.2.2.2.2⟩

/-- 水平跨度望远镜恒等式：`dx_start + dx_mid + dx_end = R - L`。 -/
theorem buildSatDisks_dx_sum_eq (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    let ds := buildSatDisks σ hs
    let hne := buildSatDisks_ne_nil σ hs
    let dx_start := (ds.head hne).r * cos (ds.head hne).g_in
    let dx_end := (ds.getLast hne).r * cos (ds.getLast hne).g_out
    let dx_mid := ((List.range (ds.length - 1)).map (fun i =>
      if hi : i + 1 < ds.length then
        let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
        let d₂ := ds[i + 1]'hi
        (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
      else 0)).sum
    dx_start + dx_mid + dx_end = R - L := by
  have htwo : 2 ≤ bs.length := hs.two_le
  have hstart := (buildSatDisks_start_fields σ hs).2.2.2.2.2.2.2.2.2.2.1
  have hend := (buildSatDisks_end_fields σ hs).2.2.2.2.2.2.2.2.2.2.1
  let f : ℕ → ℝ := fun k => if hk : k < bs.length then bs[k].x else 0
  have hmid : ((List.range ((buildSatDisks σ hs).length - 1)).map (fun i =>
      if hi : i + 1 < (buildSatDisks σ hs).length then
        let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
        let d₂ := (buildSatDisks σ hs)[i + 1]'hi
        (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
      else 0)).sum =
      (bs[bs.length - 1]'(by omega)).x - (bs[0]'(by omega)).x := by
    have hcongr : (List.range ((buildSatDisks σ hs).length - 1)).map (fun i =>
        if hi : i + 1 < (buildSatDisks σ hs).length then
          let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
          let d₂ := (buildSatDisks σ hs)[i + 1]'hi
          (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
        else 0) =
        (List.range (bs.length - 1)).map (fun i => f (i + 1) - f i) := by
      apply List.ext_getElem
      · simp [buildSatDisks_length]
      · intro i hi1 hi2
        have hi_lt : i < bs.length - 1 := by simpa using hi2
        have hi' : i + 1 < bs.length := by omega
        have hi_ds : i + 1 < (buildSatDisks σ hs).length := by rw [buildSatDisks_length]; exact hi'
        simp only [List.getElem_map, List.getElem_range, dite_eq_left hi_ds]
        have hseam := (buildSatDisks_gate_seam σ hs i hi_ds).2.2.2.2.1
        rw [hseam]
        simp only [f, dite_eq_left hi', dite_eq_left (Nat.lt_of_succ_lt hi')]
    rw [hcongr, sum_range_diff f (bs.length - 1)]
    simp only [f, dite_eq_left (show bs.length - 1 < bs.length by omega),
      dite_eq_left (show 0 < bs.length by omega)]
  dsimp only
  linarith

/-- `buildSatDisks` 的平均轨长总和精确等于输入步列表 `ss` 的平均轨长总和。 -/
theorem buildSatDisks_cost_eq_mean_sum (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs) :
    ((buildSatDisks σ hs).map (fun d => d.r * (d.b - d.a))).sum =
      (ss.map (fun s => (s.rail true + s.rail false) / 2)).sum := by
  have hsteps : bs.map BoundDisk.step = ss := hs.steps_eq
  have hmap : (buildSatDisks σ hs).map (fun d => d.r * (d.b - d.a)) =
      bs.map ((fun s => (s.rail true + s.rail false) / 2) ∘ BoundDisk.step) := by
    apply List.ext_getElem
    · simp [buildSatDisks_length]
    · intro j hj1 hj2
      have hj : j < bs.length := by simpa [buildSatDisks_length] using hj1
      simp only [List.getElem_map, buildSatDisks_getElem, buildSatDiskAt, Function.comp_apply,
        BoundDisk.step]
      exact (rail_costs_eq_mean_pm_d bs[j].d).2.2.1.symm
  rw [hmap, ← List.map_map, hsteps]

/-- 从 `StrictTailSync` 导出内部圆盘的 `atX p < atX q`（用于排除内部盘退化门重合）。 -/
theorem strictTailSync_gates_ne {x R : ℝ} {p : Sites} {ss : List Step}
    {bs : List BoundDisk} (ht : StrictTailSync x p ss R bs) :
    ∀ (j : ℕ) (hj : j + 1 < bs.length), bs[j].inGate ≠ bs[j].outGate := by
  induction ht with
  | last =>
    intro j hj; simp at hj
  | next d _ _ hpq _ ih =>
    intro j hj
    cases j with
    | zero =>
      dsimp only [List.getElem_cons_zero, BoundDisk.inGate, BoundDisk.outGate]
      intro h; rw [h] at hpq; exact hpq.false
    | succ j' =>
      exact ih j' (by simpa using hj)

/-- 从 `StrictRunSync` 导出内部圆盘的入口/出口门不重合（`inGate ≠ outGate`）。 -/
theorem strictRunSync_interior_gates_ne {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < bs.length) :
    bs[j].inGate ≠ bs[j].outGate := by
  cases hs with
  | @first _ _ _ ss' bs' _ _ _ htail =>
    cases j with
    | zero => omega
    | succ j' =>
      exact strictTailSync_gates_ne htail j' (by simp only [List.length_cons] at hj1; omega)

/-- 任意内部盘 `0 < j < bs.length - 1` 的全部几何字段（直接调用 `Lean15D.satDiskInterior_fields`）。 -/
theorem buildSatDisks_interior_fields (σ : ℕ → Bool) {L R : ℝ} {ss : List Step}
    {bs : List BoundDisk} (hs : StrictRunSync L ss R bs)
    (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < bs.length) :
    let s := (buildSatDisks σ hs)[j]'(by rw [buildSatDisks_length]; omega)
    0 < s.r ∧ 0 < s.a ∧ s.a < s.b ∧ s.b < π ∧
    -(π / 2) < s.g_in ∧ s.g_in < π / 2 ∧
    -(π / 2) < s.g_out ∧ s.g_out < π / 2 ∧
    |s.y_in| < 1 ∧ |s.y_out| < 1 ∧
    s.r * sin s.b = toll bs[j].inGate / 2 ∧
    s.r * sin s.a = toll bs[j].outGate / 2 ∧
    s.r * (s.b - s.a) = (bs[j].d.cost.rail true + bs[j].d.cost.rail false) / 2 ∧
    Z_inv s.b s.g_in s.y_in = signVal (σ j) * cos bs[j].a ∧
    Z_inv s.a s.g_out s.y_out = signVal (σ (j + 1)) * cos bs[j].a := by
  have hg := hs.geom_props
  have hprev := hg.2.2.2.2.2.2.2.2.1 (j - 1) (by omega)
  have hcurr := hg.2.2.2.2.2.2.2.2.1 j hj1
  have heq_idx : j - 1 + 1 = j := by omega
  have hp : SplitGate bs[j].inGate := by
    have hsh : bs[j - 1].outGate = bs[j].inGate := by simpa [heq_idx] using hprev.1
    rw [← hsh]; exact hprev.2.1
  have hq : SplitGate bs[j].outGate := hcurr.2.1
  have hne : bs[j].inGate ≠ bs[j].outGate := strictRunSync_interior_gates_ne hs j hj0 hj1
  have heq := buildSatDisks_interior_eq σ hs j hj0 hj1
  dsimp only
  rw [heq]
  exact interior_fields_boundDisk (σ j) (σ (j + 1)) bs[j] hp hq hne

/-! ## 6. 对接 `UpperRedTeam.potential_telescope_upper_bound` 的总装定理 -/

/-- **总装定理 A（直接接望远镜主定理）**：
    对任意 `StrictRunSync L ss R bs` 与门符号序列 `σ : ℕ → Bool`，全部几何条件、内部门接缝、
    首尾虚拟门（`b = π, y_in = -1` 与 `a = 0, y_out = 1`）以及水平总跨度 `dx = R - L` 均自动证毕。
    **仅**显式保留盘内势不等式 `hdisk` 与盘间固定门单调性 `hK_gate`（条件 (i)）。 -/
theorem strictRunSync_mean_cost_le_U_mul_span {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (σ : ℕ → Bool) {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs)
    -- 未证局部势函数条件 (ii)/(iii)（盘内势不减）
    (hdisk : ∀ d ∈ buildSatDisks σ hs,
      F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in)
    -- 未证局部势函数条件 (i)（盘间固定门换盘不增）
    (hK_gate : ∀ i (hi : i + 1 < (buildSatDisks σ hs).length),
      let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
      let d₂ := (buildSatDisks σ hs)[i + 1]'hi
      K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out) :
    (ss.map (fun s => (s.rail true + s.rail false) / 2)).sum ≤ U * (R - L) := by
  let ds := buildSatDisks σ hs
  let hne := buildSatDisks_ne_nil σ hs
  have hgate : ∀ i (hi : i + 1 < ds.length),
      let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
      let d₂ := ds[i + 1]'hi
      d₁.r * sin d₁.a = d₂.r * sin d₂.b ∧
      d₁.g_out = d₂.g_in ∧ d₁.y_out = d₂.y_in ∧
      0 ≤ d₁.r * sin d₁.a ∧
      K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out := by
    intro i hi
    have hs_i := buildSatDisks_gate_seam σ hs i hi
    exact ⟨hs_i.1, hs_i.2.2.1, hs_i.2.2.2.1, hs_i.2.1.le, hK_gate i hi⟩
  have hstart : (ds.head hne).b = π := (buildSatDisks_start_fields σ hs).2.1
  have hend : (ds.getLast hne).a = 0 := (buildSatDisks_end_fields σ hs).2.1
  have htel := potential_telescope_upper_bound (U := U) (K := K) ds hne hdisk hgate hstart hend
  have hdx := buildSatDisks_dx_sum_eq σ hs
  have hcost := buildSatDisks_cost_eq_mean_sum σ hs
  dsimp only at htel hdx
  rw [hdx, hcost] at htel
  exact htel

/-- 推论：在总装定理 A 条件下，`price ss ≤ U * (R - L)`。 -/
theorem strictRunSync_price_le_U_mul_span {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (σ : ℕ → Bool) {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs)
    (hdisk : ∀ d ∈ buildSatDisks σ hs,
      F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in)
    (hK_gate : ∀ i (hi : i + 1 < (buildSatDisks σ hs).length),
      let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
      let d₂ := (buildSatDisks σ hs)[i + 1]'hi
      K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out) :
    price ss ≤ U * (R - L) :=
  (price_le_mean_sum ss).trans (strictRunSync_mean_cost_le_U_mul_span σ hs hdisk hK_gate)

/-- **总装定理 B（显式拆分饱和平衡条件与势函数条件 (i)/(ii)/(iii)）**：
    - 显式保留**饱和平衡条件** `hbal`（及两端虚拟门同号 `hσ_start`, `hσ_end`）；
    - 由 `Lean15D.disk_same_sign_open_interpolation_domain`、`same_sign_theta_eq`、
      `switch_pos_to_neg_contact`、`switch_neg_to_pos_contact` 与 `Z_inv` 自动放电每盘的角域、
      相位守恒与接触角 `α` 几何前提；
    - 仅显式保留势函数条件：
      - `(i)` `hK_gate`：盘间固定门换盘不增；
      - `(ii_same)`：在已验证角域 `|g(t)| < π/2 ∧ |y(t)| < 1`（`(a, b)` 内全成立）与 `Z_inv`
        守恒的同号盘上，`F_K` 不减（含首盘 `b = π, y_in = -1` 与末盘 `a = 0, y_out = 1`）；
      - `(iii_switch)`：在已验证 `0 < α < b`、`a ≤ α`、`α + sin α = b - sin b` 与相位关系的
        内部换号盘上，`F_K(a, g_out, y_out) ≤ F_K(b, g_in, y_in)`。 -/
theorem strictRunSync_saturated_upper_bound {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (σ : ℕ → Bool) {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs)
    -- 未证饱和平衡条件（论文 Prop. sat）
    (hσ_start : σ 0 = σ 1)
    (hσ_end : σ (bs.length - 1) = σ bs.length)
    (hbal : ∀ j (hj : j < bs.length),
      diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0)
    -- 未证局部势函数条件 (i)：盘间固定门换盘不增
    (hK_gate : ∀ i (hi : i + 1 < (buildSatDisks σ hs).length),
      let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
      let d₂ := (buildSatDisks σ hs)[i + 1]'hi
      K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out)
    -- 未证局部势函数条件 (ii)：同号盘（含两端虚拟门单侧极限）沿已证插值域的势不减
    (hK_same : ∀ j (hj : j < bs.length),
      σ j = σ (j + 1) →
      let d := (buildSatDisks σ hs)[j]'(by rw [buildSatDisks_length]; exact hj)
      let θ := d.g_in + sin d.b
      let β := signVal (σ j) * (bs[j].a - π / 2)
      θ = d.g_out + sin d.a →
      (∀ t, d.a < t → t < d.b →
        -(π / 2) < θ - sin t ∧ θ - sin t < π / 2 ∧
        |(-sin β - cos t * sin (θ - sin t)) / (sin t * cos (θ - sin t))| < 1) →
      Z_inv d.b d.g_in d.y_in = signVal (σ j) * cos bs[j].a →
      Z_inv d.a d.g_out d.y_out = signVal (σ j) * cos bs[j].a →
      F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in)
    -- 未证局部势函数条件 (iii)：内部换号盘（已证接触角 α 存在与相位关系）的势不减
    (hK_switch : ∀ j (_hj0 : 0 < j) (hj1 : j + 1 < bs.length),
      σ j ≠ σ (j + 1) →
      let d := (buildSatDisks σ hs)[j]'(by rw [buildSatDisks_length]; omega)
      d.g_out = -d.g_in - (sin d.b + sin d.a) →
      (∃ α : ℝ, 0 < α ∧ α < d.b ∧ d.a ≤ α ∧
        α + sin α = d.b - sin d.b ∧
        d.g_out + sin d.a = (-d.g_in - (d.b - α)) + sin α) →
      Z_inv d.b d.g_in d.y_in = signVal (σ j) * cos bs[j].a →
      Z_inv d.a d.g_out d.y_out = signVal (σ (j + 1)) * cos bs[j].a →
      F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in) :
    (ss.map (fun s => (s.rail true + s.rail false) / 2)).sum ≤ U * (R - L) ∧
    price ss ≤ U * (R - L) := by
  have hdisk : ∀ d ∈ buildSatDisks σ hs,
      F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in := by
    intro d hd
    obtain ⟨j, hj_ds, rfl⟩ := List.mem_iff_getElem.mp hd
    have hj : j < bs.length := by simpa [buildSatDisks_length] using hj_ds
    have hdeg := hs.geom_props.2.2.2.2.2.2.2.1 j hj
    have hr : 0 < bs[j].d.r := hdeg.1
    have ha0 : 0 < bs[j].d.a := hdeg.2.1
    have hapi : bs[j].d.a < π := hdeg.2.2.1
    have hsame_branch : σ j = σ (j + 1) →
        F_K U K ((buildSatDisks σ hs)[j]'hj_ds).a ((buildSatDisks σ hs)[j]'hj_ds).g_out
          ((buildSatDisks σ hs)[j]'hj_ds).y_out ≤
        F_K U K ((buildSatDisks σ hs)[j]'hj_ds).b ((buildSatDisks σ hs)[j]'hj_ds).g_in
          ((buildSatDisks σ hs)[j]'hj_ds).y_in := by
      intro hσeq
      have hbal_j : diskBalanceResidual (σ j) (σ j) bs[j].d = 0 := by
        simpa [← hσeq] using hbal j hj
      have hθ : gIn (σ j) bs[j].d + sin (halfIn bs[j].d) =
          gOut (σ j) bs[j].d + sin (halfOut bs[j].d) :=
        same_sign_theta_eq bs[j].d hr hbal_j
      have hθ' : ((buildSatDisks σ hs)[j]'hj_ds).g_in + sin ((buildSatDisks σ hs)[j]'hj_ds).b =
          ((buildSatDisks σ hs)[j]'hj_ds).g_out + sin ((buildSatDisks σ hs)[j]'hj_ds).a := by
        simp only [buildSatDisks_getElem, buildSatDiskAt, ← hσeq]
        exact hθ
      have hdom : ∀ t, ((buildSatDisks σ hs)[j]'hj_ds).a < t →
          t < ((buildSatDisks σ hs)[j]'hj_ds).b →
          -(π / 2) < (((buildSatDisks σ hs)[j]'hj_ds).g_in +
              sin ((buildSatDisks σ hs)[j]'hj_ds).b) - sin t ∧
          (((buildSatDisks σ hs)[j]'hj_ds).g_in +
              sin ((buildSatDisks σ hs)[j]'hj_ds).b) - sin t < π / 2 ∧
          |(-sin (signVal (σ j) * (bs[j].a - π / 2)) -
              cos t * sin ((((buildSatDisks σ hs)[j]'hj_ds).g_in +
                sin ((buildSatDisks σ hs)[j]'hj_ds).b) - sin t)) /
            (sin t * cos ((((buildSatDisks σ hs)[j]'hj_ds).g_in +
                sin ((buildSatDisks σ hs)[j]'hj_ds).b) - sin t))| < 1 := by
        intro t ht1 ht2
        simp only [buildSatDisks_getElem, buildSatDiskAt] at ht1 ht2 ⊢
        exact disk_same_sign_open_interpolation_domain bs[j].d hr ha0 hapi hbal_j ht1 ht2
      have hZ_pair :
          Z_inv ((buildSatDisks σ hs)[j]'hj_ds).b ((buildSatDisks σ hs)[j]'hj_ds).g_in
            ((buildSatDisks σ hs)[j]'hj_ds).y_in = signVal (σ j) * cos bs[j].a ∧
          Z_inv ((buildSatDisks σ hs)[j]'hj_ds).a ((buildSatDisks σ hs)[j]'hj_ds).g_out
            ((buildSatDisks σ hs)[j]'hj_ds).y_out = signVal (σ j) * cos bs[j].a := by
        by_cases hj0 : j = 0
        · subst hj0
          have hs0 := buildSatDisks_start_fields σ hs
          have hhead : (buildSatDisks σ hs)[0]'hj_ds =
              (buildSatDisks σ hs).head (buildSatDisks_ne_nil σ hs) := by
            rw [List.head_eq_getElem]
          rw [hhead]
          exact ⟨hs0.2.2.2.2.2.2.2.2.2.2.2.1, by simpa [← hσeq] using hs0.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · by_cases hjN : j + 1 = bs.length
          · have hjeq : j = bs.length - 1 := by omega
            have hsN := buildSatDisks_end_fields σ hs
            have hlast : (buildSatDisks σ hs)[j]'hj_ds =
                (buildSatDisks σ hs).getLast (buildSatDisks_ne_nil σ hs) := by
              rw [List.getLast_eq_getElem]
              congr 1; simp [buildSatDisks_length]; omega
            rw [hlast]
            refine ⟨?_, ?_⟩
            · simpa [hjeq] using hsN.2.2.2.2.2.2.2.2.2.2.2.1
            · simpa [hjeq, hσ_end] using hsN.2.2.2.2.2.2.2.2.2.2.2.2
          · have hsf := buildSatDisks_interior_fields σ hs j (by omega) (by omega)
            exact ⟨hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              by simpa [← hσeq] using hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      exact hK_same j hj hσeq hθ' hdom hZ_pair.1 hZ_pair.2
    by_cases hσeq : σ j = σ (j + 1)
    · exact hsame_branch hσeq
    · -- 换号情形：首盘/末盘已被 `hσ_start` / `hσ_end` 排除，必为内部盘
      have hj0 : 0 < j := by
        by_contra h; push Not at h
        have : j = 0 := by omega
        subst this; exact hσeq hσ_start
      have hj1 : j + 1 < bs.length := by
        by_contra h; push Not at h
        have : j = bs.length - 1 := by omega
        have heq_s : σ j = σ (j + 1) := by
          rw [this, show bs.length - 1 + 1 = bs.length by omega]
          exact hσ_end
        exact hσeq heq_s
      have hg := hs.geom_props
      have hprev := hg.2.2.2.2.2.2.2.2.1 (j - 1) (by omega)
      have hcurr := hg.2.2.2.2.2.2.2.2.1 j hj1
      have hp : SplitGate bs[j].inGate := by
        have hsh : bs[j - 1].outGate = bs[j].inGate := by
          simpa [show j - 1 + 1 = j by omega] using hprev.1
        rw [← hsh]; exact hprev.2.1
      have hq : SplitGate bs[j].outGate := hcurr.2.1
      have hsf := buildSatDisks_interior_fields σ hs j hj0 hj1
      have hZ1 : Z_inv ((buildSatDisks σ hs)[j]'hj_ds).b ((buildSatDisks σ hs)[j]'hj_ds).g_in
          ((buildSatDisks σ hs)[j]'hj_ds).y_in = signVal (σ j) * cos bs[j].a :=
        hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hZ2 : Z_inv ((buildSatDisks σ hs)[j]'hj_ds).a ((buildSatDisks σ hs)[j]'hj_ds).g_out
          ((buildSatDisks σ hs)[j]'hj_ds).y_out = signVal (σ (j + 1)) * cos bs[j].a :=
        hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hsw_geom :
          ((buildSatDisks σ hs)[j]'hj_ds).g_out =
            -((buildSatDisks σ hs)[j]'hj_ds).g_in -
              (sin ((buildSatDisks σ hs)[j]'hj_ds).b + sin ((buildSatDisks σ hs)[j]'hj_ds).a) ∧
          ∃ α : ℝ, 0 < α ∧ α < ((buildSatDisks σ hs)[j]'hj_ds).b ∧
            ((buildSatDisks σ hs)[j]'hj_ds).a ≤ α ∧
            α + sin α = ((buildSatDisks σ hs)[j]'hj_ds).b - sin ((buildSatDisks σ hs)[j]'hj_ds).b ∧
            ((buildSatDisks σ hs)[j]'hj_ds).g_out + sin ((buildSatDisks σ hs)[j]'hj_ds).a =
              (-((buildSatDisks σ hs)[j]'hj_ds).g_in - (((buildSatDisks σ hs)[j]'hj_ds).b - α)) +
                sin α := by
        simp only [buildSatDisks_getElem, buildSatDiskAt,
          show ¬ (j = 0) by omega, show ¬ (j + 1 = bs.length) by omega, ↓reduceIte]
        have hbal_j := hbal j hj
        cases h1 : σ j <;> cases h2 : σ (j + 1)
        · exact (hσeq (h1.trans h2.symm)).elim
        · rw [h1, h2] at hbal_j
          have hsw := switch_neg_to_pos_contact bs[j].d hp hq hbal_j
          exact ⟨hsw.1, hsw.2.2⟩
        · rw [h1, h2] at hbal_j
          have hsw := switch_pos_to_neg_contact bs[j].d hp hq hbal_j
          exact ⟨hsw.1, hsw.2.2⟩
        · exact (hσeq (h1.trans h2.symm)).elim
      exact hK_switch j hj0 hj1 hσeq hsw_geom.1 hsw_geom.2 hZ1 hZ2
  have hmean := strictRunSync_mean_cost_le_U_mul_span σ hs hdisk hK_gate
  exact ⟨hmean, (price_le_mean_sum ss).trans hmean⟩

/-- 从原始 `StrictRun L ss R` 入口直接调用：返回同步绑定的 `bs` 与 `ds = buildSatDisks σ hs`
    并推出平均轨长界与 `price ss ≤ U * (R - L)`。 -/
theorem strictRun_saturated_upper_bound {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {L R : ℝ} {ss : List Step} (h : StrictRun L ss R)
    (hcert : ∀ (bs : List BoundDisk) (hs : StrictRunSync L ss R bs),
      ∃ σ : ℕ → Bool,
        (∀ d ∈ buildSatDisks σ hs,
          F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in) ∧
        (∀ i (hi : i + 1 < (buildSatDisks σ hs).length),
          let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
          let d₂ := (buildSatDisks σ hs)[i + 1]'hi
          K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out)) :
    (ss.map (fun s => (s.rail true + s.rail false) / 2)).sum ≤ U * (R - L) ∧
    price ss ≤ U * (R - L) := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  obtain ⟨σ, hdisk, hK_gate⟩ := hcert bs hs
  have hmean := strictRunSync_mean_cost_le_U_mul_span σ hs hdisk hK_gate
  exact ⟨hmean, (price_le_mean_sum ss).trans hmean⟩

/-- 直接对接 `Strict.reduce_strict` 矛盾结论的包装定理。 -/
theorem strictRun_not_excess {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {L R : ℝ} {ss : List Step} (h : StrictRun L ss R)
    (hcert : ∀ (bs : List BoundDisk) (hs : StrictRunSync L ss R bs),
      ∃ σ : ℕ → Bool,
        (∀ d ∈ buildSatDisks σ hs,
          F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in) ∧
        (∀ i (hi : i + 1 < (buildSatDisks σ hs).length),
          let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
          let d₂ := (buildSatDisks σ hs)[i + 1]'hi
          K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out)) :
    ¬ (U * (R - L) < price ss) :=
  not_lt_of_ge (strictRun_saturated_upper_bound h hcert).2

/-! ## 7. 负测试反例与非平凡双盘实例验证 -/

/-- 反例 1：若缺失盘间条件 `(i)`（`K(b_{i+1}, g, y) ≤ K(a_i, g, y)`），
    即使满足双盘链全部几何、接缝、首尾虚拟门与盘内条件 `(ii)`，`cost ≤ U * (dx_start + dx_mid + dx_end)`
    仍可严格失效。 -/
theorem counterexample_missing_gate_monotonicity :
    ∃ (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) (ds : List SatDisk) (hne : ds ≠ []),
      (∀ d ∈ ds, F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in) ∧
      (∀ i (hi : i + 1 < ds.length),
        let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
        let d₂ := ds[i + 1]'hi
        d₁.r * sin d₁.a = d₂.r * sin d₂.b ∧
        d₁.g_out = d₂.g_in ∧ d₁.y_out = d₂.y_in ∧
        0 ≤ d₁.r * sin d₁.a) ∧
      (ds.head hne).b = π ∧
      (ds.getLast hne).a = 0 ∧
      U * ((ds.head hne).r * cos (ds.head hne).g_in +
        ((List.range (ds.length - 1)).map (fun i =>
          if hi : i + 1 < ds.length then
            let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
            let d₂ := ds[i + 1]'hi
            (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
          else 0)).sum +
        (ds.getLast hne).r * cos (ds.getLast hne).g_out) <
      (ds.map (fun d => d.r * (d.b - d.a))).sum := by
  let Kbad : ℝ → ℝ → ℝ → ℝ := fun a _ _ => if a = π / 6 then 10 else -10
  let p1 : SatDisk := {
    r := 1, b := π, a := π / 2, g_in := 0, g_out := 0, y_in := -1, y_out := 0,
    hr := by norm_num
  }
  let p2 : SatDisk := {
    r := 2, b := π / 6, a := 0, g_in := 0, g_out := 0, y_in := 0, y_out := 1,
    hr := by norm_num
  }
  have hne : [p1, p2] ≠ [] := by simp
  refine ⟨1, Kbad, [p1, p2], hne, ?_, ?_, rfl, rfl, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · unfold F_K Kbad p1
      have hne_pi : π ≠ π / 6 := by linarith [Real.pi_pos]
      have hne_2 : π / 2 ≠ π / 6 := by linarith [Real.pi_pos]
      simp only [hne_pi, hne_2, ↓reduceIte, cos_pi, sin_pi, cos_pi_div_two, sin_pi_div_two,
        cos_zero]
      linarith [Real.pi_lt_four]
    · unfold F_K Kbad p2
      simp only [↓reduceIte, show (0 : ℝ) ≠ π / 6 by linarith [Real.pi_pos],
        cos_zero, sin_zero, sin_pi_div_six, cos_pi_div_six]
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.pi_lt_four]
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, p1, p2,
      sin_pi_div_two, sin_pi_div_six]
    norm_num
  · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.range_one,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      dite_eq_left (by norm_num : 0 + 1 < 2), List.getElem_cons_zero, List.getElem_cons_succ,
      p1, p2, cos_zero, cos_pi_div_two, cos_pi_div_six]
    -- LHS = 1 * (1 + (0 - √3) + 2) = 3 - √3 < 2; RHS = π/2 + π/3 = 5π/6 > 2.5
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 3 := by
      have h1 : (1 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    linarith [Real.pi_gt_three]

private def witnessQ : Sites := fun i => xyArc 0 1 (π / 2) i (π / 6)

private theorem witnessQ_eq_right (i : Bool) :
    xyArc 0 1 (π / 2) i (π / 6) = xyArc 1 1 (π / 2) i (-(π / 6)) := by
  have hx : (0 : ℝ) + 1 * sin (π / 6) = 1 + 1 * sin (-(π / 6)) := by
    rw [sin_neg, sin_pi_div_six]; ring
  have hy : (if i then (1 : ℝ) else -1) * 1 * (cos (π / 6) - cos (radian (π / 2) i)) =
      (if i then (1 : ℝ) else -1) * 1 * (cos (-(π / 6)) - cos (radian (π / 2) i)) := by
    rw [cos_neg]
  unfold xyArc
  exact congrArg₂ xy hx hy

private def witnessD1 : DiskData (pole (-1)) witnessQ where
  x := 0
  r := 1
  a := π / 2
  hr := by norm_num
  ha := by linarith [Real.pi_pos]
  bound := by linarith [Real.pi_pos]
  u := fun _ => -(π / 2)
  v := fun _ => π / 6
  lo := fun i => by cases i <;> simp [radian, show π - π / 2 = π / 2 by ring]
  order := fun _ => by linarith [Real.pi_pos]
  hi := fun i => by cases i <;> simp [radian, show π - π / 2 = π / 2 by ring] <;> linarith [Real.pi_pos]
  start := fun i => by
    apply PiLp.ext; intro k; fin_cases k
    · simp [pole, xyArc, radian, sin_neg, sin_pi_div_two]
    · simp [pole, xyArc, radian, show π - π / 2 = π / 2 by ring, cos_neg, cos_pi_div_two]
  stop := fun _ => rfl

private def witnessD2 : DiskData witnessQ (pole 2) where
  x := 1
  r := 1
  a := π / 2
  hr := by norm_num
  ha := by linarith [Real.pi_pos]
  bound := by linarith [Real.pi_pos]
  u := fun _ => -(π / 6)
  v := fun _ => π / 2
  lo := fun i => by cases i <;> simp [radian, show π - π / 2 = π / 2 by ring] <;> linarith [Real.pi_pos]
  order := fun _ => by linarith [Real.pi_pos]
  hi := fun i => by cases i <;> simp [radian, show π - π / 2 = π / 2 by ring]
  start := fun i => witnessQ_eq_right i
  stop := fun i => by
    apply PiLp.ext; intro k; fin_cases k
    · simp [pole, xyArc, radian, sin_pi_div_two]; norm_num
    · simp [pole, xyArc, radian, show π - π / 2 = π / 2 by ring, cos_pi_div_two]

private theorem witnessQ_split : SplitGate witnessQ := by
  have hpi_sub : π - π / 2 = π / 2 := by ring
  constructor
  · change 0 < 1 * 1 * (cos (π / 6) - cos (π / 2))
    rw [cos_pi_div_two, cos_pi_div_six]; norm_num
  · change -1 * 1 * (cos (π / 6) - cos (π - π / 2)) < 0
    rw [hpi_sub, cos_pi_div_two, cos_pi_div_six]; norm_num

private theorem witnessQ_atX : atX witnessQ = 1 / 2 := by
  unfold atX
  have hpi_sub : π - π / 2 = π / 2 := by ring
  simp only [witnessQ, xyArc, radian, hpi_sub, cos_pi_div_two, cos_pi_div_six, sin_pi_div_six,
    ↓reduceIte, Bool.false_eq_true, xy0, xy1]
  have hden : Real.sqrt 3 / 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

private theorem witness_dx_sum_helper {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (hLR : L < R) (hblen : bs.length = 2) :
    ∃ (L' R' : ℝ) (ss' : List Step) (bs' : List BoundDisk) (hs' : StrictRunSync L' ss' R' bs'),
      L' < R' ∧ bs'.length = 2 ∧
      (buildSatDisks (fun _ => true) hs').length = 2 ∧
      let ds := buildSatDisks (fun _ => true) hs'
      let hne := buildSatDisks_ne_nil (fun _ => true) hs'
      (ds.head hne).r * cos (ds.head hne).g_in +
      ((List.range (ds.length - 1)).map (fun i =>
        if hi : i + 1 < ds.length then
          let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
          let d₂ := ds[i + 1]'hi
          (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
        else 0)).sum +
      (ds.getLast hne).r * cos (ds.getLast hne).g_out = R' - L' :=
  ⟨L, R, ss, bs, hs, hLR, hblen, by rw [buildSatDisks_length, hblen],
    buildSatDisks_dx_sum_eq (fun _ => true) hs⟩

/-- 反例/实证 2：显式构造一条非退化双盘 `StrictRunSync` 实例，核验 `buildSatDisks_dx_sum_eq`
    与 `buildSatDisks_gate_seam` 在 `dx_mid ≠ 0` 的真实链上非平凡成立。 -/
theorem witness_two_disk_strictRunSync_dx_sum :
    ∃ (L R : ℝ) (ss : List Step) (bs : List BoundDisk) (hs : StrictRunSync L ss R bs),
      L < R ∧ bs.length = 2 ∧
      (buildSatDisks (fun _ => true) hs).length = 2 ∧
      let ds := buildSatDisks (fun _ => true) hs
      let hne := buildSatDisks_ne_nil (fun _ => true) hs
      (ds.head hne).r * cos (ds.head hne).g_in +
      ((List.range (ds.length - 1)).map (fun i =>
        if hi : i + 1 < ds.length then
          let d₁ := ds[i]'(Nat.lt_of_succ_lt hi)
          let d₂ := ds[i + 1]'hi
          (d₁.r * cos d₁.a - d₂.r * cos d₂.b) * cos d₁.g_out
        else 0)).sum +
      (ds.getLast hne).r * cos (ds.getLast hne).g_out = R - L := by
  have hlx : witnessD1.leftX = -1 := by
    change (0 : ℝ) - 1 * sin (π / 2) = -1; rw [sin_pi_div_two]; norm_num
  have hrx : witnessD2.rightX = 2 := by
    change (1 : ℝ) + 1 * sin (π / 2) = 2; rw [sin_pi_div_two]; norm_num
  have htail := StrictTailSync.last witnessD2 (x := 0)
    (by change (0 : ℝ) < 1; norm_num)
    (by rw [witnessQ_atX, hrx]; norm_num)
  have hs := StrictRunSync.first witnessD1 witnessQ_split
    (by rw [hlx, witnessQ_atX]; norm_num) htail
  exact witness_dx_sum_helper hs (by rw [hlx, hrx]; norm_num) rfl

/-! ## 8. 公理审计（全部仅允许标准三公理 `[propext, Classical.choice, Quot.sound]`） -/

#print axioms satDiskFirstGen_fields
#print axioms satDiskLastGen_fields
#print axioms strictTailSync_last_is_resetRight
#print axioms strictRunSync_first_is_resetLeft
#print axioms strictRunSync_last_is_resetRight
#print axioms sum_range_diff
#print axioms finish_le_add_sum_rail
#print axioms price_le_mean_sum
#print axioms buildSatDisks_length
#print axioms buildSatDisks_ne_nil
#print axioms buildSatDisks_head_eq
#print axioms buildSatDisks_getLast_eq
#print axioms buildSatDisks_interior_eq
#print axioms buildSatDisks_start_fields
#print axioms buildSatDisks_end_fields
#print axioms buildSatDisks_gate_seam
#print axioms buildSatDisks_dx_sum_eq
#print axioms buildSatDisks_cost_eq_mean_sum
#print axioms strictTailSync_gates_ne
#print axioms strictRunSync_interior_gates_ne
#print axioms buildSatDisks_interior_fields
#print axioms strictRunSync_mean_cost_le_U_mul_span
#print axioms strictRunSync_price_le_U_mul_span
#print axioms strictRunSync_saturated_upper_bound
#print axioms strictRun_saturated_upper_bound
#print axioms strictRun_not_excess
#print axioms counterexample_missing_gate_monotonicity
#print axioms witness_two_disk_strictRunSync_dx_sum

end

end DT.Lean16D
