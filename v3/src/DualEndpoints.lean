import Verify
import SameStrip
import StripGateBridge

/-!
# Lean11A: 首条带与重复条带双端点完整枚举分类、池成员封闭与 `passed_sound` 接入

本模块严格针对 `Lean10E` 暴露的双端点缺口（`StripData.same_rail_pair_dichotomy` 与
`dual_endpoint_support_counterexample`）以及 `Lean06/strip.py` 的 `endpoints` 构造：
1. **零双侧切向假设**：绝不在端点处假设 `NormalAt`；通过显式有限 `Four` 见证直接排除非门双端点。
2. **四类端点严格区分**：通过 `EndpointKind`（`samePoint` / `gate` / `four` / `spoke`）
   明确区分同点、同参数门、有限 `Four` 见证与换向圆扇形辐条，全部接入 `Verify.Passed` 与
   `Verify.passed_sound`；并形式化证明空圆上任意双端点均满足 `¬ Four K p q`（阐明为何换向圆
   双端点 `(B, W)` 等只能走 `.spoke` 分支而不能走 `.four`）。
3. **单条带 16 个有序端点对完全枚举**：对 `StripEnd = {topLo, topHi, botLo, botHi}` 的全部
   16 个有序对证出精确计数（4 个 `.samePoint`、4 个 `.gate`、8 个 `.four`、0 个 `.spoke`），
   仅需 4 个无序非门双端点的有限 `Four` 见证即可自动覆蓋全部 16 对。
4. **池成员资格重建与禁用见证排除**：证明 `Similar.four_map`（含正定向保持与反定向反射时见证对调
   `(a, b) ↦ (g.f b, g.f a)`）与迭代版 `Similar.four_iterate`，将 `j = 1` 重复条带上严格落入
   `W.bodySet ⊆ W.pool` 的有限见证自动传给所有 `j = 1 + m` 复制条带（覆盖 `level 1 × level 1` 与
   `level 1 × level 2` 等 `bodySet` 测试）；同时证明任何违反 `S`-几何封闭或 `V`-标签缩放的点
   （对应 `strip.py` 混入的 `T:21`、`U:0`）严格不属于 `W.pool` 与 `W.bodySet`。
5. **闭条带全集合流**：将 `SameStrip`（至少一内点）+ `StripGateBridge`（全段门长等式）+
   本文双端点 `Four` 见证合并，在**不假设端点 `NormalAt`** 的前提下，对整条闭条带（含全部内点
   与全部双端点，及任意相似复制层）直接接入 `Verify.Passed` 与 `Verify.passed_sound`。
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-! ## 1. `Four` 对称性、单调性与相似/反射映射下的等变性 -/

/-- `Four` 的集合单调性：若见证落入子集 `A ⊆ D`（如 `bodySet ⊆ pool ⊆ K` 或 `frontSet ⊆ K`），
    则 `Four A p q` 直接推出 `Four D p q`。 -/
theorem four_mono {A D : Set P} {p q : P} (hsub : A ⊆ D) (h : Four A p q) : Four D p q := by
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  exact ⟨a, hsub ha, b, hsub hb, h1, h2, h3⟩

/-- `Four` 对 `(p, q)` 的对称性（交换 `(p, q)` 并交换见证 `(a, b)`）。 -/
theorem four_swap {D : Set P} {p q : P} (h : Four D q p) : Four D p q := by
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  refine ⟨b, hb, a, ha, ?_, ?_, ?_⟩
  · have : turn p q b = -turn q p b := by unfold turn; ring
    linarith
  · have : turn p q a = -turn q p a := by unfold turn; ring
    linarith
  · have hinc : inc p q b a = inc q p a b := by
      unfold inc turn
      rw [norm2, norm2, norm2, norm2]
      ring
    linarith

/-- `Similar` 下距离平方的精确缩放：`‖g.f x - g.f y‖² = g.k² * ‖x - y‖²`。 -/
theorem Similar.norm_sub_sq_map (g : Similar) (x y : P) :
    ‖g.f x - g.f y‖ ^ 2 = g.k ^ 2 * ‖x - y‖ ^ 2 := by
  have h := g.scale x y
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [h]
  ring

/-- `Similar` 下 `inc` 的精确代数等变恒等式：
    `inc (g.f p) (g.f q) (g.f a) (g.f b) = g.k^4 * g.a * g.b * inc p q a b`。
    正定向（`g.a * g.b = 1`）保持符号，反定向反射（`g.a * g.b = -1`）翻转符号。 -/
theorem Similar.inc_map_eq (g : Similar) (p q a b : P) :
    inc (g.f p) (g.f q) (g.f a) (g.f b) = g.k ^ 4 * g.a * g.b * inc p q a b := by
  rw [translated_inc, translated_inc]
  rw [g.turn_map, g.turn_map, g.turn_map]
  rw [g.norm_sub_sq_map b p, g.norm_sub_sq_map a p, g.norm_sub_sq_map q p]
  ring

/-- `inc` 交换两个见证 `(a, b)` 时反号：`inc p q b a = -inc p q a b`。 -/
theorem inc_swap_witness (p q a b : P) : inc p q b a = -inc p q a b := by
  unfold inc turn
  ring

/-- `Similar` 的定向因子 `g.a * g.b` 必为 `+1`（正定向）或 `-1`（反定向反射）。 -/
theorem Similar.orient_cases (g : Similar) : g.a * g.b = 1 ∨ g.a * g.b = -1 := by
  have hsq : (g.a * g.b) ^ 2 = 1 := by
    calc
      (g.a * g.b) ^ 2 = g.a ^ 2 * g.b ^ 2 := by ring
      _ = 1 * 1 := by rw [g.ax, g.byy]
      _ = 1 := one_mul 1
  rcases mul_eq_zero.mp (show (g.a * g.b - 1) * (g.a * g.b + 1) = 0 by nlinarith) with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- `Similar` 保持 `Four`（自动覆盖正定向相似与反定向反射相似 `S`）：
    - 当 `g.a * g.b = 1` 时，保持见证顺序 `(g.f a, g.f b)`；
    - 当 `g.a * g.b = -1` 时（如本构造的复共轭反射相似 `S`），显式对调见证为 `(g.f b, g.f a)`。 -/
theorem Similar.four_map (g : Similar) {A D : Set P} {p q : P}
    (hsub : ∀ x ∈ A, g.f x ∈ D) (h : Four A p q) :
    Four D (g.f p) (g.f q) := by
  rcases h with ⟨a, ha, b, hb, hta, htb, hinc⟩
  have hk2 : 0 < g.k ^ 2 := pow_pos g.pos 2
  have hk4 : 0 < g.k ^ 4 := pow_pos g.pos 4
  rcases g.orient_cases with hpos | hneg
  · refine ⟨g.f a, hsub a ha, g.f b, hsub b hb, ?_, ?_, ?_⟩
    · rw [g.turn_map]
      have : g.k ^ 2 * g.a * g.b * turn p q a = g.k ^ 2 * (g.a * g.b) * turn p q a := by ring
      rw [this, hpos, mul_one]
      exact mul_pos hk2 hta
    · rw [g.turn_map]
      have : g.k ^ 2 * g.a * g.b * turn p q b = g.k ^ 2 * (g.a * g.b) * turn p q b := by ring
      rw [this, hpos, mul_one]
      exact mul_neg_of_pos_of_neg hk2 htb
    · rw [g.inc_map_eq]
      have : g.k ^ 4 * g.a * g.b * inc p q a b = g.k ^ 4 * (g.a * g.b) * inc p q a b := by ring
      rw [this, hpos, mul_one]
      exact mul_neg_of_pos_of_neg hk4 hinc
  · refine ⟨g.f b, hsub b hb, g.f a, hsub a ha, ?_, ?_, ?_⟩
    · rw [g.turn_map]
      have : g.k ^ 2 * g.a * g.b * turn p q b = g.k ^ 2 * (g.a * g.b) * turn p q b := by ring
      rw [this, hneg]
      nlinarith
    · rw [g.turn_map]
      have : g.k ^ 2 * g.a * g.b * turn p q a = g.k ^ 2 * (g.a * g.b) * turn p q a := by ring
      rw [this, hneg]
      nlinarith
    · rw [inc_swap_witness, g.inc_map_eq]
      have : -(g.k ^ 4 * g.a * g.b * inc p q a b) = -(g.k ^ 4 * (g.a * g.b) * inc p q a b) := by
        ring
      rw [this, hneg]
      nlinarith

/-- `Similar` 在封闭池 `D` 上的 `m` 次迭代保持 `Four`（覆盖全部重复条带层 `j = 1 + m`）。 -/
theorem Similar.four_iterate (g : Similar) {D : Set P} {p q : P}
    (hclosed : ∀ x ∈ D, g.f x ∈ D) (m : ℕ) (h : Four D p q) :
    Four D (g.f^[m] p) (g.f^[m] q) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact g.four_map hclosed ih

/-- 封闭池下任意 `m` 次迭代仍留在池内。 -/
theorem iterate_mem_of_closed {f : P → P} {D : Set P}
    (hclosed : ∀ x ∈ D, f x ∈ D) (m : ℕ) {x : P} (hx : x ∈ D) :
    f^[m] x ∈ D := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hclosed _ ih

/-- `Similar` 迭代下的距离缩放：`dist (g.f^[m] p) (g.f^[m] q) = g.k^m * dist p q`。 -/
theorem Similar.scale_iterate (g : Similar) (m : ℕ) (p q : P) :
    dist (g.f^[m] p) (g.f^[m] q) = g.k ^ m * dist p q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', g.scale, ih, pow_succ']
    ring

/-- 池标签缩放恒等式的 `m` 次迭代版本：对 `x, y ∈ W.pool`，
    `|h (W.S.f^[m] y) - h (W.S.f^[m] x)| = W.S.k^m * |h y - h x|`。 -/
theorem Window.labels_iterate {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) (m : ℕ) {x y : P} (hx : x ∈ W.pool) (hy : y ∈ W.pool) :
    |h (W.S.f^[m] y) - h (W.S.f^[m] x)| = W.S.k ^ m * |h y - h x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hxm : W.S.f^[m] x ∈ W.pool := iterate_mem_of_closed W.copies m hx
    have hym : W.S.f^[m] y ∈ W.pool := iterate_mem_of_closed W.copies m hy
    rw [W.labels _ hxm _ hym, ih, pow_succ']
    ring

/-- 池中门长恒等式在任意 `m` 次迭代后保持：`(|h q - h p| = dist p q)` 自动传递至第 `m` 层副本。 -/
theorem Window.gate_eq_iterate {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) (m : ℕ) {p q : P}
    (hp : p ∈ W.pool) (hq : q ∈ W.pool) (hgate : |h q - h p| = dist p q) :
    |h (W.S.f^[m] q) - h (W.S.f^[m] p)| = dist (W.S.f^[m] p) (W.S.f^[m] q) := by
  rw [W.labels_iterate m hp hq, W.S.scale_iterate m p q, hgate]

/-! ## 2. 池成员资格反证定理（严格排除 `bodySet` 禁用见证，如 `T:21` 与 `U:0`） -/

/-- 若 `W.S.f w ∉ K`（例如 `T:21` 的像 `S(T:21)` 与整个 `P0` 射线距离 `≥ 5.917e-5` 而不属 `K`），
    则 `w` 严格不属于 `W.pool`，亦不属于 `W.bodySet`。 -/
theorem not_mem_pool_of_image_not_mem {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) {w : P} (hout : W.S.f w ∉ K) :
    w ∉ W.pool ∧ w ∉ W.bodySet := by
  have hnp : w ∉ W.pool := fun hw => hout (W.sub (W.copies w hw))
  exact ⟨hnp, fun hb => hnp (W.later hb)⟩

/-- 若 `w` 相对某个 `pool` 点 `x₀` 违反标签缩放 `|h (S.f w) - h (S.f x₀)| ≠ S.k * |h w - h x₀|`
    （例如 `U:0` 虽几何满足 `S(U:0) = R0:0`，但标签偏移 `|V(h(U:0)) - h(R0:0)| ≈ 2.525e-6 > 0`），
    则 `w` 严格不属于 `W.pool`，亦不属于 `W.bodySet`。 -/
theorem not_mem_pool_of_label_mismatch {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) {x₀ w : P} (hx₀ : x₀ ∈ W.pool)
    (hmis : |h (W.S.f w) - h (W.S.f x₀)| ≠ W.S.k * |h w - h x₀|) :
    w ∉ W.pool ∧ w ∉ W.bodySet := by
  have hnp : w ∉ W.pool := fun hw => hmis (W.labels x₀ hx₀ w hw)
  exact ⟨hnp, fun hb => hnp (W.later hb)⟩

/-! ## 3. 四类端点严格分类枚举与 `Verify.passed_sound` 接入 -/

/-- 端点对的四类严格几何分类（互斥、无双侧切向假设）：
    - `samePoint`：同点 `p = q`；
    - `gate`：同参数门，满足精确门长恒等式 `|h q - h p| = dist p q`；
    - `four`：由有限点集中的显式 `Four` 见证直接排除；
    - `spoke`：共圆/换向圆扇形辐条阻断 `tag p q`（导出 `Barrier T p q`）。 -/
inductive EndpointKind where
  | samePoint
  | gate
  | four
  | spoke
  deriving DecidableEq, Repr

/-- 对应四类端点的精确几何证据谓词。 -/
def EndpointEvidence (D : Set P) (tag : P → P → Prop) (h : P → ℝ) (p q : P) :
    EndpointKind → Prop
  | .samePoint => p = q
  | .gate      => |h q - h p| = dist p q
  | .four      => Four D p q
  | .spoke     => tag p q

/-- 四类端点证据均可直接转化为 `Verify.Passed D tag h p q`（零 `NormalAt`/`Bracket` 假设）。 -/
theorem EndpointEvidence.to_passed {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    {k : EndpointKind} (ev : EndpointEvidence D tag h p q k) :
    Passed D tag h p q := by
  cases k with
  | samePoint =>
    left
    subst ev
    simp
  | gate =>
    left
    exact ev.le
  | four =>
    exact .inr (.inr (.inl ev))
  | spoke =>
    exact .inr (.inl ev)

/-- 直接接入 `Verify.passed_sound`：任意满足 `EndpointEvidence` 的端点对均满足 `Check` 目标。 -/
theorem EndpointEvidence.sound {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q v : P} {s : ℝ}
    {k : EndpointKind} (ev : EndpointEvidence D tag h p q k)
    (supp : Support D p q s v) (gap : dist p q < |h q - h p|) :
    tag p q :=
  passed_sound ev.to_passed supp gap

/-- 严格区分非辐条三类与辐条类：对于 `samePoint`、`gate`、`four`（即 `k ≠ .spoke`），
    `Support D p q s v` 与 `dist p q < |h q - h p|` 直接推出 `False`（完全不依赖 `tag` 或 `Spokes`）。 -/
theorem EndpointEvidence.nonSpoke_contradict {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {p q v : P} {s : ℝ} {k : EndpointKind}
    (hne : k ≠ .spoke) (ev : EndpointEvidence D tag h p q k)
    (supp : Support D p q s v) (gap : dist p q < |h q - h p|) :
    False := by
  cases k with
  | samePoint =>
    subst ev
    simp at gap
  | gate =>
    dsimp [EndpointEvidence] at ev
    linarith
  | four =>
    exact excludes_four supp ev
  | spoke =>
    exact (hne rfl).elim

/-- 由换向圆 `Spokes` 经 `Fans.fan_pair` 直接产出 `.spoke` 证据并接入 `Passed`。 -/
theorem endpointEvidence_spoke_of_fan_pair {D : Set P} {T : ℕ → Mesh} {F : CircleChart}
    {tag : P → P → Prop} {h : P → ℝ} {l r d a c : ℝ}
    (htag : ∀ x y, Barrier T x y → tag x y)
    (fan : Spokes T F l r d) (rd : r < d) (dl : d < l + 2 * π)
    (ha : a ∈ Icc l r) (hc : c ∈ Icc l r) (hne : a ≠ c) :
    EndpointEvidence D tag h (F.atAngle a) (F.atAngle c) .spoke :=
  htag _ _ (fan_pair fan rd dl ha hc hne)

/-- 由显式横截辐条 `Spoke.Blocked` 经 `block_barrier` 直接产出 `.spoke` 证据并接入 `Passed`。 -/
theorem endpointEvidence_spoke_of_blocked {D : Set P} {T : ℕ → Mesh} {F : P → P → Prop}
    {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (htag : ∀ x y, Barrier T x y → tag x y)
    (mesh : ∀ a b, F a b → ∃ w : ℕ → P, Tendsto w atTop (𝓝 b) ∧ ∀ᶠ n in atTop, (T n).edge a (w n))
    (hblk : Blocked F p q) :
    EndpointEvidence D tag h p q .spoke :=
  htag _ _ (block_barrier mesh hblk)

/-- 空圆不可用 `Four` 定理：若圆心 `o`、半径 `r` 的圆包含 `p, q` 且所有站点 `z ∈ D` 均满足
    `r² ≤ ‖z - o‖²`（即该圆为空圆，如换向圆 `a_j` 或暴露圆 `c`），则 `¬ Four D p q`。
    这从数学上严格证出换向圆双端点 `(B, W)` 与 `(U, W1)` 绝不能落入 `.four`，必须走 `.spoke`。 -/
theorem not_four_on_empty_circle {D : Set P} {o p q : P} {r : ℝ}
    (hp : ‖p - o‖ ^ 2 = r ^ 2) (hq : ‖q - o‖ ^ 2 = r ^ 2)
    (hempty : ∀ z ∈ D, r ^ 2 ≤ ‖z - o‖ ^ 2) :
    ¬ Four D p q := by
  intro hfour
  -- 利用 `o` 为圆心的支撑圆 `Support D p q s v`（按 `r_norm` 归一化）直接调用 `excludes_four`
  have hval_eq : ∀ z : P, val 1 o z = ‖z - o‖ ^ 2 - ‖o‖ ^ 2 := by
    intro z
    unfold val
    rw [one_mul, norm_sub_sq_real, real_inner_comm]
    ring
  have hden : 0 < (1 : ℝ) + ‖o‖ := by linarith [norm_nonneg o]
  have htie : val 1 o p = val 1 o q := by
    rw [hval_eq p, hval_eq q, hp, hq]
  have hmin : ∀ z ∈ D, val 1 o p ≤ val 1 o z := by
    intro z hz
    rw [hval_eq p, hval_eq z, hp]
    linarith [hempty z hz]
  obtain ⟨s, v, hsupp⟩ := normalize_contact (a := 1) (u := o) zero_le_one hden htie hmin
  exact excludes_four hsupp hfour

/-! ## 4. 单条带 4 端点的有限枚举（全部 16 个有序对）与完全分类定理 -/

/-- 单条带闭区间 `[lo, hi]` 上上下两条轨道的 4 个端点（精确对应 `Lean06/strip.py` 的 `E[0..3]`）：
    - `topLo`：`E[0] = p_1(lo)`（首条带 `C`，重复条带 `W`）
    - `topHi`：`E[1] = p_1(hi)`（首条带 `T`，重复条带 `P`）
    - `botLo`：`E[2] = p_{-1}(lo)`（首条带 `Z`，重复条带 `T`）
    - `botHi`：`E[3] = p_{-1}(hi)`（首条带 `B`，重复条带 `U`） -/
inductive StripEnd where
  | topLo
  | topHi
  | botLo
  | botHi
  deriving DecidableEq, Repr

namespace StripEnd

/-- 全部 4 个端点的显式列表（用于有限枚举计数，无需 `native_decide`）。 -/
def all : List StripEnd := [.topLo, .topHi, .botLo, .botHi]

/-- 全部 16 个有序端点对的显式列表。 -/
def allPairs : List (StripEnd × StripEnd) :=
  all.flatMap fun e₁ => all.map fun e₂ => (e₁, e₂)

/-- 端点对应的轨道符号 `σ ∈ {1, -1}`。 -/
def railSign : StripEnd → ℝ
  | .topLo => 1
  | .topHi => 1
  | .botLo => -1
  | .botHi => -1

/-- 端点对应的参数位置 `g ∈ {S.lo, S.hi}`。 -/
def param (S : StripData) : StripEnd → ℝ
  | .topLo => S.lo
  | .topHi => S.hi
  | .botLo => S.lo
  | .botHi => S.hi

/-- 端点在平面 `P` 上的具体坐标。 -/
def pt (S : StripData) (e : StripEnd) : P :=
  S.rail e.railSign (e.param S)

theorem railSign_sq (e : StripEnd) : e.railSign ^ 2 = 1 := by
  cases e <;> norm_num [railSign]

theorem param_mem_Icc {S : StripData} (hle : S.lo ≤ S.hi) (e : StripEnd) :
    e.param S ∈ Icc S.lo S.hi := by
  cases e
  · exact ⟨le_rfl, hle⟩
  · exact ⟨hle, le_rfl⟩
  · exact ⟨le_rfl, hle⟩
  · exact ⟨hle, le_rfl⟩

/-- 16 个有序端点对的确定性四路分类函数：
    - 同点（4 对）→ `.samePoint`
    - 同参数左/右门（4 对）→ `.gate`
    - 异参数非门双端点（8 对）→ `.four`
    - 辐条（0 对）→ 从不出现 `.spoke`！ -/
def classifyPair : StripEnd → StripEnd → EndpointKind
  | .topLo, .topLo => .samePoint
  | .topHi, .topHi => .samePoint
  | .botLo, .botLo => .samePoint
  | .botHi, .botHi => .samePoint
  | .topLo, .botLo => .gate
  | .botLo, .topLo => .gate
  | .topHi, .botHi => .gate
  | .botHi, .topHi => .gate
  | _, _           => .four

theorem classifyPair_symm (e₁ e₂ : StripEnd) :
    classifyPair e₁ e₂ = classifyPair e₂ e₁ := by
  cases e₁ <;> cases e₂ <;> rfl

theorem classifyPair_never_spoke (e₁ e₂ : StripEnd) :
    classifyPair e₁ e₂ ≠ .spoke := by
  cases e₁ <;> cases e₂ <;> decide

/-- 内核可验证的穷尽计数（纯内核 `rfl` / `decide`，零 `native_decide`）：
    16 个有序对 = 4 同点 + 4 门 + 8 `Four` + 0 辐条。 -/
theorem classifyPair_counts :
    allPairs.length = 16 ∧
    (allPairs.filter fun p => classifyPair p.1 p.2 == .samePoint).length = 4 ∧
    (allPairs.filter fun p => classifyPair p.1 p.2 == .gate).length = 4 ∧
    (allPairs.filter fun p => classifyPair p.1 p.2 == .four).length = 8 ∧
    (allPairs.filter fun p => classifyPair p.1 p.2 == .spoke).length = 0 := by
  decide

theorem mem_allPairs (e₁ e₂ : StripEnd) : (e₁, e₂) ∈ allPairs := by
  cases e₁ <;> cases e₂ <;> simp [allPairs, all]

end StripEnd

/-- 单条带 4 对无序非门双端点的有限 `Four` 见证包（零双侧切向 `NormalAt` 假设！）：
    精确对应 `Lean06/strip.py` 第 38 行的 `[(0,1), (2,3), (0,3), (2,1)]`：
    - `topPair`：`topLo → topHi`（`j=0: C→T`，`j=1: W→P`）
    - `botPair`：`botLo → botHi`（`j=0: Z→B`，`j=1: T→U`）
    - `diagTopBot`：`topLo → botHi`（`j=0: C→B`，`j=1: W→U`）
    - `diagBotTop`：`botLo → topHi`（`j=0: Z→T`，`j=1: T→P`） -/
structure StripDualFourWitnesses (D : Set P) (S : StripData) : Prop where
  topPair    : Four D (StripEnd.topLo.pt S) (StripEnd.topHi.pt S)
  botPair    : Four D (StripEnd.botLo.pt S) (StripEnd.botHi.pt S)
  diagTopBot : Four D (StripEnd.topLo.pt S) (StripEnd.botHi.pt S)
  diagBotTop : Four D (StripEnd.botLo.pt S) (StripEnd.topHi.pt S)

theorem StripDualFourWitnesses.mono {A D : Set P} {S : StripData}
    (hsub : A ⊆ D) (w : StripDualFourWitnesses A S) :
    StripDualFourWitnesses D S :=
  ⟨four_mono hsub w.topPair, four_mono hsub w.botPair,
   four_mono hsub w.diagTopBot, four_mono hsub w.diagBotTop⟩

/-- 单条带全部 16 个有序端点对的完整分类证据定理（逐项覆盖 `topLo, topHi, botLo, botHi` × 自身）：
    不假设任何端点 `NormalAt`。 -/
theorem strip_all_16_endpoints_classified {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData}
    (hgate_lo : |h (StripEnd.topLo.pt S) - h (StripEnd.botLo.pt S)| =
      dist (StripEnd.topLo.pt S) (StripEnd.botLo.pt S))
    (hgate_hi : |h (StripEnd.topHi.pt S) - h (StripEnd.botHi.pt S)| =
      dist (StripEnd.topHi.pt S) (StripEnd.botHi.pt S))
    (hfour : StripDualFourWitnesses D S)
    (e₁ e₂ : StripEnd) :
    EndpointEvidence D tag h (e₁.pt S) (e₂.pt S) (StripEnd.classifyPair e₁ e₂) := by
  cases e₁ <;> cases e₂
  -- topLo × {topLo, topHi, botLo, botHi}
  · exact rfl
  · exact hfour.topPair
  · simpa [EndpointEvidence, StripEnd.classifyPair, abs_sub_comm] using hgate_lo
  · exact hfour.diagTopBot
  -- topHi × {topLo, topHi, botLo, botHi}
  · exact four_swap hfour.topPair
  · exact rfl
  · exact four_swap hfour.diagBotTop
  · simpa [EndpointEvidence, StripEnd.classifyPair, abs_sub_comm] using hgate_hi
  -- botLo × {topLo, topHi, botLo, botHi}
  · simpa [EndpointEvidence, StripEnd.classifyPair, dist_comm] using hgate_lo
  · exact hfour.diagBotTop
  · exact rfl
  · exact hfour.botPair
  -- botHi × {topLo, topHi, botLo, botHi}
  · exact four_swap hfour.diagTopBot
  · simpa [EndpointEvidence, StripEnd.classifyPair, dist_comm] using hgate_hi
  · exact four_swap hfour.botPair
  · exact rfl

/-- 单条带全部 16 个有序端点对直接满足 `Verify.Passed` 并接入 `Verify.passed_sound`。 -/
theorem strip_all_16_endpoints_passed {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData}
    (hgate_lo : |h (StripEnd.topLo.pt S) - h (StripEnd.botLo.pt S)| =
      dist (StripEnd.topLo.pt S) (StripEnd.botLo.pt S))
    (hgate_hi : |h (StripEnd.topHi.pt S) - h (StripEnd.botHi.pt S)| =
      dist (StripEnd.topHi.pt S) (StripEnd.botHi.pt S))
    (hfour : StripDualFourWitnesses D S)
    (e₁ e₂ : StripEnd) :
    Passed D tag h (e₁.pt S) (e₂.pt S) :=
  (strip_all_16_endpoints_classified (tag := tag) hgate_lo hgate_hi hfour e₁ e₂).to_passed

theorem strip_all_16_endpoints_sound {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {s : ℝ} {v : P}
    (hgate_lo : |h (StripEnd.topLo.pt S) - h (StripEnd.botLo.pt S)| =
      dist (StripEnd.topLo.pt S) (StripEnd.botLo.pt S))
    (hgate_hi : |h (StripEnd.topHi.pt S) - h (StripEnd.botHi.pt S)| =
      dist (StripEnd.topHi.pt S) (StripEnd.botHi.pt S))
    (hfour : StripDualFourWitnesses D S)
    (e₁ e₂ : StripEnd)
    (supp : Support D (e₁.pt S) (e₂.pt S) s v)
    (gap : dist (e₁.pt S) (e₂.pt S) < |h (e₂.pt S) - h (e₁.pt S)|) :
    tag (e₁.pt S) (e₂.pt S) :=
  passed_sound (strip_all_16_endpoints_passed hgate_lo hgate_hi hfour e₁ e₂) supp gap

/-! ## 5. 重复条带（`j = 1 + m`）经 `Window.pool` 与 `Similar` 迭代的无限层双端点闭环 -/

/-- 对任意重复条带复制层 `m : ℕ`（`j = 1 + m`，含 `j = 1, 2, 3, ...`），
    只要基重复条带（`j = 1`）的 4 个端点都在 `W.pool` 中、左/右门长恒等式在 `j = 1` 成立、
    且 4 个无序非门双端点的有限 `Four` 见证严格落在 `W.bodySet`（已彻底剔除 `core` 点 `T:21, U:0`！），
    则全部 `16` 个有序端点对在第 `m` 次迭代副本上仍全部满足精确四路分类 `EndpointEvidence`。 -/
theorem repeated_strip_all_16_endpoints_classified_iterate
    {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) {S : StripData}
    (hend_pool : ∀ ep : StripEnd, ep.pt S ∈ W.pool)
    (hgate_lo : |h (StripEnd.topLo.pt S) - h (StripEnd.botLo.pt S)| =
      dist (StripEnd.topLo.pt S) (StripEnd.botLo.pt S))
    (hgate_hi : |h (StripEnd.topHi.pt S) - h (StripEnd.botHi.pt S)| =
      dist (StripEnd.topHi.pt S) (StripEnd.botHi.pt S))
    (hfour_body : StripDualFourWitnesses W.bodySet S)
    (m : ℕ) (e₁ e₂ : StripEnd) :
    EndpointEvidence W.pool W.tag h
      (W.S.f^[m] (e₁.pt S)) (W.S.f^[m] (e₂.pt S)) (StripEnd.classifyPair e₁ e₂) := by
  have hfour_pool : StripDualFourWitnesses W.pool S := hfour_body.mono W.later
  have hgl : |h (W.S.f^[m] (StripEnd.topLo.pt S)) - h (W.S.f^[m] (StripEnd.botLo.pt S))| =
      dist (W.S.f^[m] (StripEnd.topLo.pt S)) (W.S.f^[m] (StripEnd.botLo.pt S)) := by
    have h1 := W.gate_eq_iterate m (hend_pool .botLo) (hend_pool .topLo)
      (by simpa [dist_comm] using hgate_lo)
    simpa [dist_comm] using h1
  have hgh : |h (W.S.f^[m] (StripEnd.topHi.pt S)) - h (W.S.f^[m] (StripEnd.botHi.pt S))| =
      dist (W.S.f^[m] (StripEnd.topHi.pt S)) (W.S.f^[m] (StripEnd.botHi.pt S)) := by
    have h1 := W.gate_eq_iterate m (hend_pool .botHi) (hend_pool .topHi)
      (by simpa [dist_comm] using hgate_hi)
    simpa [dist_comm] using h1
  have hf_top := W.S.four_iterate W.copies m hfour_pool.topPair
  have hf_bot := W.S.four_iterate W.copies m hfour_pool.botPair
  have hf_dtb := W.S.four_iterate W.copies m hfour_pool.diagTopBot
  have hf_dbt := W.S.four_iterate W.copies m hfour_pool.diagBotTop
  cases e₁ <;> cases e₂
  · exact rfl
  · exact hf_top
  · simpa [EndpointEvidence, StripEnd.classifyPair, abs_sub_comm] using hgl
  · exact hf_dtb
  · exact four_swap hf_top
  · exact rfl
  · exact four_swap hf_dbt
  · simpa [EndpointEvidence, StripEnd.classifyPair, abs_sub_comm] using hgh
  · simpa [EndpointEvidence, StripEnd.classifyPair, dist_comm] using hgl
  · exact hf_dbt
  · exact rfl
  · exact hf_bot
  · exact four_swap hf_dtb
  · simpa [EndpointEvidence, StripEnd.classifyPair, dist_comm] using hgh
  · exact four_swap hf_bot
  · exact rfl

/-- 重复条带任意第 `m` 层副本全部 16 个有序端点对直接满足 `Verify.Passed W.pool` 并接入 `passed_sound`。 -/
theorem repeated_strip_all_16_endpoints_passed_iterate
    {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) {S : StripData}
    (hend_pool : ∀ ep : StripEnd, ep.pt S ∈ W.pool)
    (hgate_lo : |h (StripEnd.topLo.pt S) - h (StripEnd.botLo.pt S)| =
      dist (StripEnd.topLo.pt S) (StripEnd.botLo.pt S))
    (hgate_hi : |h (StripEnd.topHi.pt S) - h (StripEnd.botHi.pt S)| =
      dist (StripEnd.topHi.pt S) (StripEnd.botHi.pt S))
    (hfour_body : StripDualFourWitnesses W.bodySet S)
    (m : ℕ) (e₁ e₂ : StripEnd) :
    Passed W.pool W.tag h (W.S.f^[m] (e₁.pt S)) (W.S.f^[m] (e₂.pt S)) :=
  (repeated_strip_all_16_endpoints_classified_iterate W hend_pool hgate_lo hgate_hi
    hfour_body m e₁ e₂).to_passed

theorem repeated_strip_all_16_endpoints_sound_iterate
    {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) {S : StripData} {s : ℝ} {v : P}
    (hend_pool : ∀ ep : StripEnd, ep.pt S ∈ W.pool)
    (hgate_lo : |h (StripEnd.topLo.pt S) - h (StripEnd.botLo.pt S)| =
      dist (StripEnd.topLo.pt S) (StripEnd.botLo.pt S))
    (hgate_hi : |h (StripEnd.topHi.pt S) - h (StripEnd.botHi.pt S)| =
      dist (StripEnd.topHi.pt S) (StripEnd.botHi.pt S))
    (hfour_body : StripDualFourWitnesses W.bodySet S)
    (m : ℕ) (e₁ e₂ : StripEnd)
    (supp : Support W.pool (W.S.f^[m] (e₁.pt S)) (W.S.f^[m] (e₂.pt S)) s v)
    (gap : dist (W.S.f^[m] (e₁.pt S)) (W.S.f^[m] (e₂.pt S)) <
      |h (W.S.f^[m] (e₂.pt S)) - h (W.S.f^[m] (e₁.pt S))|) :
    W.tag (W.S.f^[m] (e₁.pt S)) (W.S.f^[m] (e₂.pt S)) :=
  passed_sound
    (repeated_strip_all_16_endpoints_passed_iterate W hend_pool hgate_lo hgate_hi hfour_body m e₁ e₂)
    supp gap

/-! ## 6. 与 `Lean10E`（`SameStrip`）和 `StripGateBridge` 合流：整条闭条带零双侧切向接入 `Passed` -/

/-- 闭条带 `({1, -1} × [lo, hi])²` 上任意两点对的完全穷尽四路二分：
    1. 同点（`g_p = g_q ∧ σ_p = σ_q`）
    2. 同参数门（`g_p = g_q ∧ σ_p = -σ_q`）
    3. 相异参数且至少一点为内点（`g_p ≠ g_q ∧ (g_p ∈ Ioo ∨ g_q ∈ Ioo)`）
    4. 相异参数双端点对（`∃ e₁ e₂ : StripEnd, ... ∧ classifyPair e₁ e₂ = .four`） -/
theorem closed_strip_pair_classification {S : StripData}
    {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) :
    (g_p = g_q ∧ σ_p = σ_q) ∨
    (g_p = g_q ∧ σ_p = -σ_q) ∨
    (g_p ≠ g_q ∧ (g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi)) ∨
    (∃ e₁ e₂ : StripEnd,
      S.rail σ_p g_p = e₁.pt S ∧ S.rail σ_q g_q = e₂.pt S ∧
      StripEnd.classifyPair e₁ e₂ = .four) := by
  have hσp_cases : σ_p = 1 ∨ σ_p = -1 := by
    rcases mul_eq_zero.mp (show (σ_p - 1) * (σ_p + 1) = 0 by nlinarith) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have hσq_cases : σ_q = 1 ∨ σ_q = -1 := by
    rcases mul_eq_zero.mp (show (σ_q - 1) * (σ_q + 1) = 0 by nlinarith) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  by_cases heq : g_p = g_q
  · rcases hσp_cases with rfl | rfl <;> rcases hσq_cases with rfl | rfl
    · exact .inl ⟨heq, rfl⟩
    · exact .inr (.inl ⟨heq, by norm_num⟩)
    · exact .inr (.inl ⟨heq, by norm_num⟩)
    · exact .inl ⟨heq, rfl⟩
  · rcases S.same_rail_pair_dichotomy hp hq heq with hint | hend
    · exact .inr (.inr (.inl ⟨heq, hint⟩))
    · right; right; right
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hσp_cases with rfl | rfl <;> rcases hσq_cases with rfl | rfl
        · exact ⟨.topLo, .topHi, rfl, rfl, rfl⟩
        · exact ⟨.topLo, .botHi, rfl, rfl, rfl⟩
        · exact ⟨.botLo, .topHi, rfl, rfl, rfl⟩
        · exact ⟨.botLo, .botHi, rfl, rfl, rfl⟩
      · rcases hσp_cases with rfl | rfl <;> rcases hσq_cases with rfl | rfl
        · exact ⟨.topHi, .topLo, rfl, rfl, rfl⟩
        · exact ⟨.topHi, .botLo, rfl, rfl, rfl⟩
        · exact ⟨.botHi, .topLo, rfl, rfl, rfl⟩
        · exact ⟨.botHi, .botLo, rfl, rfl, rfl⟩

/-- 由双端点 `StripDualFourWitnesses` 取出任意分类为 `.four` 的 `(e₁, e₂)` 的 `Four` 证据。 -/
theorem StripDualFourWitnesses.four_of_classify {D : Set P} {S : StripData}
    (w : StripDualFourWitnesses D S) {e₁ e₂ : StripEnd}
    (hcls : StripEnd.classifyPair e₁ e₂ = .four) :
    Four D (e₁.pt S) (e₂.pt S) := by
  cases e₁ <;> cases e₂ <;> simp [StripEnd.classifyPair] at hcls
  · exact w.topPair
  · exact w.diagTopBot
  · exact four_swap w.topPair
  · exact four_swap w.diagBotTop
  · exact w.diagBotTop
  · exact w.botPair
  · exact four_swap w.diagTopBot
  · exact four_swap w.botPair

/-- **整条闭条带（含全部内点 + 全部 16 个双端点对）直接接入 `Verify.Passed`**，
    **完全不假设端点双侧切向 `NormalAt`**！
    - 同点 → `|h q - h p| ≤ dist p q`
    - 门 → 由门长恒等式 `hgate` 直接进入 `|h q - h p| ≤ dist p q`
    - 至少含一内点的相异参数对 → 由 `SameStrip` 的 `strip_bracket_*` 直接进入 `Bracket D p q ∨ Bracket D q p`
    - 非门双端点（8 个有序对）→ 由 `StripDualFourWitnesses D S` 直接进入 `Four D p q` -/
theorem closed_strip_passed {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData}
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ D)
    (hbot_mem : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ D)
    (hgate : ∀ g ∈ Icc S.lo S.hi,
      |h (S.rail 1 g) - h (S.rail (-1) g)| = dist (S.rail 1 g) (S.rail (-1) g))
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hcurv_top : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos_top : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguard_top : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ D, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hdiff_neg : ∀ σ_p : ℝ, σ_p ^ 2 = 1 → ∀ g_p ∈ Ioo S.lo S.hi, ∀ g_q ∈ Icc S.lo S.hi,
      ⟪S.normal σ_p g_p, S.rail (-σ_p) g_q - S.rail σ_p g_p⟫ < 0)
    (hfour : StripDualFourWitnesses D S)
    {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) :
    Passed D tag h (S.rail σ_p g_p) (S.rail σ_q g_q) := by
  have hσp_cases : σ_p = 1 ∨ σ_p = -1 := by
    rcases mul_eq_zero.mp (show (σ_p - 1) * (σ_p + 1) = 0 by nlinarith) with h1 | h1
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have hσq_cases : σ_q = 1 ∨ σ_q = -1 := by
    rcases mul_eq_zero.mp (show (σ_q - 1) * (σ_q + 1) = 0 by nlinarith) with h1 | h1
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have hnhds : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Ioo S.lo S.hi, ∀ᶠ u in 𝓝 g, S.rail σ u ∈ D := by
    intro σ hσ g hg
    refine Filter.mem_of_superset (Ioo_mem_nhds hg.1 hg.2) fun u hu => ?_
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h1 | h1
    · have : σ = 1 := by linarith
      subst this; exact htop_mem u (Ioo_subset_Icc_self hu)
    · have : σ = -1 := by linarith
      subst this; exact hbot_mem u (Ioo_subset_Icc_self hu)
  have hmate : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Icc S.lo S.hi, S.rail (-σ) g ∈ D := by
    intro σ hσ g hg
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h1 | h1
    · have : σ = 1 := by linarith
      subst this; exact hbot_mem g hg
    · have : σ = -1 := by linarith
      subst this; simpa using htop_mem g hg
  rcases closed_strip_pair_classification hσp hσq hp hq with
    ⟨rfl, rfl⟩ | ⟨rfl, hneg_σ⟩ | ⟨hne, hint⟩ | ⟨e₁, e₂, he₁, he₂, hcls⟩
  · -- 分支 1：同点
    left; simp
  · -- 分支 2：同参数门
    left
    rcases hσq_cases with rfl | rfl
    · have hσp_eq : σ_p = -1 := by linarith
      subst hσp_eq
      have hg := hgate g_p hp
      rw [dist_comm] at hg
      exact hg.le
    · have hσp_eq : σ_p = 1 := by linarith
      subst hσp_eq
      have hg := hgate g_p hp
      rw [abs_sub_comm] at hg
      exact hg.le
  · -- 分支 3：相异参数且至少一点为内点（调用 SameStrip.lean）
    rcases hσp_cases with rfl | rfl <;> rcases hσq_cases with rfl | rfl
    · -- 同上轨 σ = 1
      rcases hint with hp_ioo | hq_ioo
      · right; right; right; right; right; right; left
        exact S.strip_bracket_upper_rail hp_ioo hq hne
          (hnhds 1 (by norm_num) g_p hp_ioo) (hbot_mem g_p hp)
          hcurv_top (fun g hg => hcos_top g hg g_p hp_ioo) (hguard_top g_p hp_ioo)
      · right; right; right; right; right; right; right
        exact S.strip_bracket_upper_rail hq_ioo hp hne.symm
          (hnhds 1 (by norm_num) g_q hq_ioo) (hbot_mem g_q hq)
          hcurv_top (fun g hg => hcos_top g hg g_q hq_ioo) (hguard_top g_q hq_ioo)
    · -- 异轨 (1, -1)
      rcases hint with hp_ioo | hq_ioo
      · right; right; right; right; right; right; left
        exact S.strip_bracket_diff_rail (by norm_num) (by norm_num) hp hq hne
          (hnhds 1 (by norm_num) g_p hp_ioo) (hmate 1 (by norm_num) g_p hp)
          (hdiff_neg 1 (by norm_num) g_p hp_ioo g_q hq)
      · right; right; right; right; right; right; right
        have hdn := hdiff_neg (-1) (by norm_num) g_q hq_ioo g_p hp
        simpa using S.strip_bracket_diff_rail (by norm_num) (by norm_num) hq hp hne.symm
          (hnhds (-1) (by norm_num) g_q hq_ioo) (hmate (-1) (by norm_num) g_q hq) hdn
    · -- 异轨 (-1, 1)
      rcases hint with hp_ioo | hq_ioo
      · right; right; right; right; right; right; left
        have hdn := hdiff_neg (-1) (by norm_num) g_p hp_ioo g_q hq
        simpa using S.strip_bracket_diff_rail (by norm_num) (by norm_num) hp hq hne
          (hnhds (-1) (by norm_num) g_p hp_ioo) (hmate (-1) (by norm_num) g_p hp) hdn
      · right; right; right; right; right; right; right
        exact S.strip_bracket_diff_rail (by norm_num) (by norm_num) hq hp hne.symm
          (hnhds 1 (by norm_num) g_q hq_ioo) (hmate 1 (by norm_num) g_q hq)
          (hdiff_neg 1 (by norm_num) g_q hq_ioo g_p hp)
    · -- 同下轨 σ = -1
      rcases hint with hp_ioo | hq_ioo
      · right; right; right; right; right; right; left
        exact S.strip_bracket_lower_rail hp_ioo hq hne
          (hnhds (-1) (by norm_num) g_p hp_ioo) (htop_mem g_p hp) hcurv_bot
      · right; right; right; right; right; right; right
        exact S.strip_bracket_lower_rail hq_ioo hp hne.symm
          (hnhds (-1) (by norm_num) g_q hq_ioo) (htop_mem g_q hq) hcurv_bot
  · -- 分支 4：8 个有序非门双端点对（直接由有限 Four 见证进入 Passed，零双侧切向假设！）
    rw [he₁, he₂]
    exact .inr (.inr (.inl (hfour.four_of_classify hcls)))

/-- 整条闭条带（含全部内点与双端点）经 `Verify.passed_sound` 排除支撑：
    **零端点双侧切向 `NormalAt` 假设**！ -/
theorem closed_strip_passed_sound {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {s : ℝ} {v : P}
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ D)
    (hbot_mem : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ D)
    (hgate : ∀ g ∈ Icc S.lo S.hi,
      |h (S.rail 1 g) - h (S.rail (-1) g)| = dist (S.rail 1 g) (S.rail (-1) g))
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hcurv_top : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos_top : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguard_top : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ D, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hdiff_neg : ∀ σ_p : ℝ, σ_p ^ 2 = 1 → ∀ g_p ∈ Ioo S.lo S.hi, ∀ g_q ∈ Icc S.lo S.hi,
      ⟪S.normal σ_p g_p, S.rail (-σ_p) g_q - S.rail σ_p g_p⟫ < 0)
    (hfour : StripDualFourWitnesses D S)
    {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi)
    (supp : Support D (S.rail σ_p g_p) (S.rail σ_q g_q) s v)
    (gap : dist (S.rail σ_p g_p) (S.rail σ_q g_q) < |h (S.rail σ_q g_q) - h (S.rail σ_p g_p)|) :
    tag (S.rail σ_p g_p) (S.rail σ_q g_q) :=
  passed_sound
    (closed_strip_passed htop_mem hbot_mem hgate hcurv_bot hcurv_top hcos_top
      hguard_top hdiff_neg hfour hσp hσq hp hq)
    supp gap

/-- 结合 `StripGateBridge.gate_label_diff_identity_on_Icc` 自动放电全段门长等式：
    若 `h` 在轨道上与速度导数函数 `h_top, h_bot` 一致且在锚点 `g₀ ∈ [lo, hi]` 满足门等式，
    则整条闭条带（含全部 16 个双端点对）无需预设门长等式即可直接接入 `Verify.passed_sound`。 -/
theorem closed_strip_passed_sound_from_speed {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} {h_top h_bot : ℝ → ℝ} {g₀ s : ℝ} {v : P}
    (hg₀ : g₀ ∈ Icc S.lo S.hi)
    (hh_top : ∀ g ∈ Icc S.lo S.hi, h (S.rail 1 g) = h_top g)
    (hh_bot : ∀ g ∈ Icc S.lo S.hi, h (S.rail (-1) g) = h_bot g)
    (hd_top : ∀ g ∈ Icc S.lo S.hi, HasDerivAt h_top (S.speed 1 g) g)
    (hd_bot : ∀ g ∈ Icc S.lo S.hi, HasDerivAt h_bot (S.speed (-1) g) g)
    (hinit : h_top g₀ - h_bot g₀ = 2 * S.r g₀ * S.x g₀)
    (htop_mem : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ D)
    (hbot_mem : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ D)
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hcurv_top : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos_top : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguard_top : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ D, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hdiff_neg : ∀ σ_p : ℝ, σ_p ^ 2 = 1 → ∀ g_p ∈ Ioo S.lo S.hi, ∀ g_q ∈ Icc S.lo S.hi,
      ⟪S.normal σ_p g_p, S.rail (-σ_p) g_q - S.rail σ_p g_p⟫ < 0)
    (hfour : StripDualFourWitnesses D S)
    {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi)
    (supp : Support D (S.rail σ_p g_p) (S.rail σ_q g_q) s v)
    (gap : dist (S.rail σ_p g_p) (S.rail σ_q g_q) < |h (S.rail σ_q g_q) - h (S.rail σ_p g_p)|) :
    tag (S.rail σ_p g_p) (S.rail σ_q g_q) := by
  have hgate : ∀ g ∈ Icc S.lo S.hi,
      |h (S.rail 1 g) - h (S.rail (-1) g)| = dist (S.rail 1 g) (S.rail (-1) g) := by
    intro g hg
    rw [hh_top g hg, hh_bot g hg]
    have hinit' : labelTop 0 h_top g₀ - labelBot h_bot g₀ = 2 * S.r g₀ * S.x g₀ := by
      simpa [labelTop, labelBot] using hinit
    have hres := (S.gate_label_diff_identity_on_Icc (X := 0) (u := h_top) (v := h_bot)
      Subset.rfl hg₀ hinit' hd_top hd_bot g hg).2.2
    simpa [labelTop, labelBot] using hres
  exact closed_strip_passed_sound htop_mem hbot_mem hgate hcurv_bot hcurv_top hcos_top
    hguard_top hdiff_neg hfour hσp hσq hp hq supp gap

/-- 重复条带任意第 `m` 层副本整条闭条带（含内点与双端点）经 `pull` 回拉直接排除支撑：
    只要基重复条带（`j = 1`）在 `W.bodySet ⊆ W.pool` 上满足闭条带条件，则对任意 `m : ℕ`
    （所有 `j = 1 + m` 层），支撑 + 标签超限立即推出 `False`（从而推出 `W.tag`）。 -/
theorem repeated_closed_strip_sound_iterate
    {K B : Set P} {e : P} {m₀ k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m₀ k T h) {S : StripData} {s : ℝ} {v : P}
    (htop_pool : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ W.pool)
    (hbot_pool : ∀ g ∈ Icc S.lo S.hi, S.rail (-1) g ∈ W.pool)
    (hgate : ∀ g ∈ Icc S.lo S.hi,
      |h (S.rail 1 g) - h (S.rail (-1) g)| = dist (S.rail 1 g) (S.rail (-1) g))
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hcurv_top : ∀ g ∈ Ioo S.lo S.hi, S.curvature 1 g < 2)
    (hcos_top : ∀ g₁ ∈ Ioo S.lo S.hi, ∀ g₂ ∈ Ioo S.lo S.hi,
      0.8 < Real.cos (S.normalAngle 1 g₁ - S.normalAngle 1 g₂))
    (hguard_body : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ W.bodySet, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫)
    (hdiff_neg : ∀ σ_p : ℝ, σ_p ^ 2 = 1 → ∀ g_p ∈ Ioo S.lo S.hi, ∀ g_q ∈ Icc S.lo S.hi,
      ⟪S.normal σ_p g_p, S.rail (-σ_p) g_q - S.rail σ_p g_p⟫ < 0)
    (hfour_body : StripDualFourWitnesses W.bodySet S)
    (m : ℕ) {σ_p σ_q g_p g_q : ℝ}
    (hσp : σ_p ^ 2 = 1) (hσq : σ_q ^ 2 = 1)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi)
    (supp : Support W.pool (W.S.f^[m] (S.rail σ_p g_p)) (W.S.f^[m] (S.rail σ_q g_q)) s v)
    (gap : dist (W.S.f^[m] (S.rail σ_p g_p)) (W.S.f^[m] (S.rail σ_q g_q)) <
      |h (W.S.f^[m] (S.rail σ_q g_q)) - h (W.S.f^[m] (S.rail σ_p g_p))|) :
    False := by
  -- 对 `m` 归纳，每步用 `pull W.S W.copies` 回拉支撑并按 `W.S.k > 0` 消去缩放因子
  have hmem_rail : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ g ∈ Icc S.lo S.hi, S.rail σ g ∈ W.pool := by
    intro σ hσ g hg
    rcases mul_eq_zero.mp (show (σ - 1) * (σ + 1) = 0 by nlinarith) with h1 | h1
    · have : σ = 1 := by linarith
      subst this; exact htop_pool g hg
    · have : σ = -1 := by linarith
      subst this; exact hbot_pool g hg
  have hp_pool : S.rail σ_p g_p ∈ W.pool := hmem_rail σ_p hσp g_p hp
  have hq_pool : S.rail σ_q g_q ∈ W.pool := hmem_rail σ_q hσq g_q hq
  -- 先把 `gap` 归约到基重复层 `m = 0`
  have hgap0 : dist (S.rail σ_p g_p) (S.rail σ_q g_q) <
      |h (S.rail σ_q g_q) - h (S.rail σ_p g_p)| := by
    rw [W.S.scale_iterate m, W.labels_iterate m hp_pool hq_pool] at gap
    exact lt_of_mul_lt_mul_left gap (pow_pos W.S.pos m).le
  -- 再把 `Support W.pool (S^[m] p) (S^[m] q)` 归纳回拉到 `Support W.pool p q`
  have hpull_iter : ∀ n : ℕ, ∀ {x y : P} {a : ℝ} {u : P},
      Support W.pool (W.S.f^[n] x) (W.S.f^[n] y) a u →
      ∃ b w, Support W.pool x y b w := by
    intro n
    induction n with
    | zero =>
      intro x y a u hs
      exact ⟨a, u, by simpa using hs⟩
    | succ n ih =>
      intro x y a u hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hs
      obtain ⟨b₁, w₁, hs₁⟩ := pull W.S W.copies hs
      exact ih hs₁
  obtain ⟨b₀, w₀, hsupp0⟩ := hpull_iter m supp
  -- 在基重复层 `m = 0` 直接应用 `closed_strip_passed`（注意使用 `tag := fun _ _ => False`，
  -- 因为条带内部与 16 个双端点对均不使用 `.spoke`！）
  have hguard_pool : ∀ g ∈ Ioo S.lo S.hi,
      ∃ b ∈ W.pool, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫ := by
    intro g hg
    obtain ⟨b, hb, hlt⟩ := hguard_body g hg
    exact ⟨b, W.later hb, hlt⟩
  exact closed_strip_passed_sound (tag := fun _ _ => False)
    htop_pool hbot_pool hgate hcurv_bot hcurv_top hcos_top hguard_pool hdiff_neg
    (hfour_body.mono W.later) hσp hσq hp hq hsupp0 hgap0

/-! ## 7. 公理审计 -/

#print axioms four_mono
#print axioms four_swap
#print axioms Similar.norm_sub_sq_map
#print axioms Similar.inc_map_eq
#print axioms inc_swap_witness
#print axioms Similar.orient_cases
#print axioms Similar.four_map
#print axioms Similar.four_iterate
#print axioms Similar.scale_iterate
#print axioms Window.labels_iterate
#print axioms Window.gate_eq_iterate
#print axioms not_mem_pool_of_image_not_mem
#print axioms not_mem_pool_of_label_mismatch
#print axioms EndpointEvidence.to_passed
#print axioms EndpointEvidence.sound
#print axioms EndpointEvidence.nonSpoke_contradict
#print axioms endpointEvidence_spoke_of_fan_pair
#print axioms endpointEvidence_spoke_of_blocked
#print axioms not_four_on_empty_circle
#print axioms StripEnd.railSign_sq
#print axioms StripEnd.param_mem_Icc
#print axioms StripEnd.classifyPair_symm
#print axioms StripEnd.classifyPair_never_spoke
#print axioms StripEnd.classifyPair_counts
#print axioms StripEnd.mem_allPairs
#print axioms StripDualFourWitnesses.mono
#print axioms StripDualFourWitnesses.four_of_classify
#print axioms strip_all_16_endpoints_classified
#print axioms strip_all_16_endpoints_passed
#print axioms strip_all_16_endpoints_sound
#print axioms repeated_strip_all_16_endpoints_classified_iterate
#print axioms repeated_strip_all_16_endpoints_passed_iterate
#print axioms repeated_strip_all_16_endpoints_sound_iterate
#print axioms closed_strip_pair_classification
#print axioms closed_strip_passed
#print axioms closed_strip_passed_sound
#print axioms closed_strip_passed_sound_from_speed
#print axioms repeated_closed_strip_sound_iterate

end
end DT
