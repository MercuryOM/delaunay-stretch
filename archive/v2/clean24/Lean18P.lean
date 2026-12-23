import TurnBase
import Lean16D

/-!
# Lean18P：平衡链到门半差与 `Lean16D` 标签接口的桥接 (`DT.Lean18P`)

本模块面向 Round18 P 组任务：
从 `h : StrictRun 0 xs 1` 与 `hbal : price xs = total xs` 出发：
1. 证明逐步 `advance` 在两轨均精确等于未裁剪到达值（`balanced_advance_eq` / `balanced_advance_eq_take`），
   以及每个前缀到达值精确等于对应轨长累加（`balanced_finish_take_eq_sum_rail`）；
2. 证明每道门处的前缀半差绝对值 `≤` 半门长（`strictRunSync_abs_halfDiff_le`），
   并在 `BoundDisk` 角参数下写出 `|ℓ_in| ≤ r sin b`、`|ℓ_out| ≤ r sin a` 与两端 `ℓ_0 = ℓ_N = 0`；
3. 导出单盘平衡标签恒等式 `r (φ_out - φ_in) + ℓ_out - ℓ_in = 0`，
   并与 `Lean16D.strictRunSync_saturated_upper_bound` 的实际接口
   （`hσ_start`, `hσ_end`, `hbal : ∀ j, diskBalanceResidual (σ j) (σ (j+1)) bs[j].d = 0`）
   建立精确对照：
   - 证明 `diskBalanceResidual` 精确等于两端门饱和偏差之差；
   - 给出精确二择一 `balanced_strictRun_sat_or_unsat`：要么构造出满足 `Lean16D`
     全部平衡标签前提的 `σ : ℕ → Bool`（直接对接 `Lean16D.strictRunSync_saturated_upper_bound`），
     要么输出某个严格未饱和内部门 `0 < j < bs.length`（`|ℓ_j| < toll (gate j) / 2`）及其精确正余量；
4. 给出纯代数负测试：平衡本身（`price = total` + 逐步无裁剪）不蕴含门饱和，
   说明未饱和内部门的排除确实是几何层缺口。

所有定理仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
-/

namespace DT.Lean18P

open Real
open DT.Ladder
open DT.Ladder.Lean15A
open DT.Lean15D
open DT.Lean16D
open DT.UpperRedTeam
open DelaunayLean.ExactUpper
open DT.Penalty

noncomputable section

/-! ## 1. 基础定义：前缀半差、均值与同步门坐标 -/

/-- 两轨标签的前缀半差 `ℓ = (p true - p false) / 2`。 -/
def halfDiff (p : Pair) : ℝ := (p true - p false) / 2

/-- 两轨标签的均值 `m = (p true + p false) / 2`。 -/
def meanTag (p : Pair) : ℝ := (p true + p false) / 2

/-- 同步圆盘列表 `bs` 中第 `j` 道门（`0` 为左虚拟门，`j < bs.length` 为 `bs[j].inGate`，
    `j = bs.length` 为右虚拟门 `bs[bs.length - 1].outGate`）。 -/
def gateAt (bs : List BoundDisk) (j : ℕ) : Sites :=
  if h : j < bs.length then bs[j].inGate
  else if h' : 0 < bs.length then bs[bs.length - 1].outGate
  else pole 0

/-- `|halfDiff p| ≤ g / 2` 与 `Ladder.Gate p g` 精确等价。 -/
theorem abs_halfDiff_le_iff_gate (p : Pair) (g : ℝ) :
    |halfDiff p| ≤ g / 2 ↔ Gate p g := by
  unfold halfDiff Gate
  constructor
  · intro h i
    rw [abs_le] at h
    cases i
    · simp only [Bool.not_false]; linarith
    · simp only [Bool.not_true]; linarith
  · intro h
    rw [abs_le]
    have h1 := h true
    have h2 := h false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- `total` 的两倍精确等于两轨各自累加之和。 -/
theorem two_mul_total_eq_sum_rails (xs : List Step) :
    2 * total xs = (xs.map (fun s => s.rail true)).sum + (xs.map (fun s => s.rail false)).sum := by
  induction xs with
  | nil => simp [total]
  | cons s rest ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- 若 `xs = pre ++ s :: suf` 上 `advance` 在某步某轨出现严格裁剪，
    则 `finish xs (flat 0)` 在该轨上严格小于该轨总和。 -/
theorem finish_lt_sum_rail_of_clipped {pre suf : List Step} {s : Step} {i : Bool}
    (hclip : advance s (finish pre (flat 0)) i < finish pre (flat 0) i + s.rail i) :
    finish (pre ++ s :: suf) (flat 0) i < ((pre ++ s :: suf).map (fun t => t.rail i)).sum := by
  rw [paste]
  change finish suf (advance s (finish pre (flat 0))) i < _
  have h1 := finish_le_add_sum_rail suf (advance s (finish pre (flat 0))) i
  have h2 := finish_le_add_sum_rail pre (flat 0) i
  simp only [flat, zero_add] at h2
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

/-! ## 2. 平衡链上逐步 `advance` 精确等于未裁剪到达值 -/

/-- **核心定理 1**：对任意 `StrictRun L xs R` 且 `price xs = total xs`，
    任意拆分 `xs = pre ++ s :: suf` 与任意轨 `i : Bool`，逐步 `advance` 均无裁剪。 -/
theorem balanced_advance_eq_general {L R : ℝ} {xs pre suf : List Step} {s : Step}
    (h : StrictRun L xs R) (hbal : price xs = total xs)
    (heq : xs = pre ++ s :: suf) (i : Bool) :
    advance s (finish pre (flat 0)) i = finish pre (flat 0) i + s.rail i := by
  apply le_antisymm (min_le_left _ _)
  by_contra hlt
  push Not at hlt
  have hstrict : finish xs (flat 0) i < (xs.map (fun t => t.rail i)).sum := by
    rw [heq]; exact finish_lt_sum_rail_of_clipped hlt
  have hother : finish xs (flat 0) (!i) ≤ (xs.map (fun t => t.rail (!i))).sum := by
    simpa [flat] using finish_le_add_sum_rail xs (flat 0) (!i)
  have hsum_pair : finish xs (flat 0) true + finish xs (flat 0) false < 2 * total xs := by
    rw [two_mul_total_eq_sum_rails]
    cases i <;> simp only [Bool.not_false, Bool.not_true] at hstrict hother <;> linarith
  have hf := flat_end h
  have hprice : finish xs (flat 0) true + finish xs (flat 0) false = 2 * price xs := by
    unfold price
    rw [hf, min_self]
    ring
  linarith

/-- Round18 P 组 `[0, 1]` 特化版：任意拆分下两轨 `advance` 均等于未裁剪到达值。 -/
theorem balanced_advance_eq {xs pre suf : List Step} {s : Step}
    (h : StrictRun 0 xs 1) (hbal : price xs = total xs)
    (heq : xs = pre ++ s :: suf) (i : Bool) :
    advance s (finish pre (flat 0)) i = finish pre (flat 0) i + s.rail i :=
  balanced_advance_eq_general h hbal heq i

/-- 下标形式：对任意 `j < xs.length` 与 `i : Bool`，
    `advance xs[j] (finish (xs.take j) (flat 0)) i = finish (xs.take j) (flat 0) i + xs[j].rail i`。 -/
theorem balanced_advance_eq_take {xs : List Step}
    (h : StrictRun 0 xs 1) (hbal : price xs = total xs)
    (j : ℕ) (hj : j < xs.length) (i : Bool) :
    advance xs[j] (finish (xs.take j) (flat 0)) i =
      finish (xs.take j) (flat 0) i + xs[j].rail i := by
  have heq : xs = xs.take j ++ xs[j] :: xs.drop (j + 1) := by
    calc xs = xs.take j ++ xs.drop j := (List.take_append_drop j xs).symm
      _ = xs.take j ++ xs[j] :: xs.drop (j + 1) := by rw [List.drop_eq_getElem_cons hj]
  exact balanced_advance_eq h hbal heq i

/-- 推论：未裁剪等价不等式 `p i + s.rail i ≤ p (!i) + s.rail (!i) + s.gate`。 -/
theorem balanced_no_clip_ineq {xs pre suf : List Step} {s : Step}
    (h : StrictRun 0 xs 1) (hbal : price xs = total xs)
    (heq : xs = pre ++ s :: suf) (i : Bool) :
    finish pre (flat 0) i + s.rail i ≤
      finish pre (flat 0) (!i) + s.rail (!i) + s.gate := by
  have h1 := balanced_advance_eq h hbal heq i
  have h2 : advance s (finish pre (flat 0)) i ≤
      finish pre (flat 0) (!i) + s.rail (!i) + s.gate := min_le_right _ _
  linarith

/-- **推论**：在平衡链上，任意前缀到达值精确等于对应轨长累加。 -/
theorem balanced_finish_take_eq_sum_rail {xs : List Step}
    (h : StrictRun 0 xs 1) (hbal : price xs = total xs)
    (k : ℕ) (hk : k ≤ xs.length) (i : Bool) :
    finish (xs.take k) (flat 0) i = ((xs.take k).map (fun s => s.rail i)).sum := by
  induction k with
  | zero => simp [finish, flat]
  | succ k ih =>
    have hk_lt : k < xs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
      append_finish, balanced_advance_eq_take h hbal k hk_lt i,
      ih (Nat.le_of_lt hk_lt)]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

/-- 拆分形式：对任意 `xs = pre ++ suf` 与轨 `i : Bool`，
    `finish pre (flat 0) i = (pre.map (fun s => s.rail i)).sum`。 -/
theorem balanced_finish_prefix_eq_sum_rail {xs pre suf : List Step}
    (h : StrictRun 0 xs 1) (hbal : price xs = total xs)
    (heq : xs = pre ++ suf) (i : Bool) :
    finish pre (flat 0) i = (pre.map (fun s => s.rail i)).sum := by
  have hk : pre.length ≤ xs.length := by rw [heq, List.length_append]; omega
  have htake : xs.take pre.length = pre := by rw [heq, List.take_left]
  rw [← htake]
  exact balanced_finish_take_eq_sum_rail h hbal pre.length hk i

/-- 相邻门之间的精确递推：`finish (xs.take (j + 1)) (flat 0) i = finish (xs.take j) (flat 0) i + xs[j].rail i`。 -/
theorem balanced_tag_step {xs : List Step}
    (h : StrictRun 0 xs 1) (hbal : price xs = total xs)
    (j : ℕ) (hj : j < xs.length) (i : Bool) :
    finish (xs.take (j + 1)) (flat 0) i =
      finish (xs.take j) (flat 0) i + xs[j].rail i := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, append_finish]
  exact balanced_advance_eq_take h hbal j hj i

/-! ## 3. 每道门的前缀半差绝对值 `≤` 半门长 -/

/-- 沿 `StrictTailSync` 传递 `Gate` 界。 -/
private theorem strictTailSync_gate_bound {x R : ℝ} {p : Sites} {xs : List Step}
    {bs : List BoundDisk} (ht : StrictTailSync x p xs R bs)
    (a : Pair) (ga : Gate a (toll p))
    (j : ℕ) (hj : j ≤ bs.length) :
    Gate (finish (xs.take j) a)
      (toll (if h : j < bs.length then bs[j].inGate
             else if h' : 0 < bs.length then bs[bs.length - 1].outGate
             else p)) := by
  induction ht generalizing a j with
  | @last x p q d _ _ =>
    cases j with
    | zero =>
      simpa [finish] using ga
    | succ j' =>
      have hj0 : j' = 0 := by simp at hj; omega
      subst hj0
      have hgt : Gate (advance d.resetRight.cost a) (toll (pole d.rightX)) := by
        simpa [DiskData.cost] using (tight a d.resetRight.cost dist_nonneg).1
      simpa [finish, advance, DiskData.cost, BoundDisk.outGate] using hgt
  | @next x v p q ss bs' d _ _ _ htail ih =>
    cases j with
    | zero =>
      simpa [finish] using ga
    | succ j' =>
      have hj' : j' ≤ bs'.length := by simp only [List.length_cons] at hj; omega
      have hstep : Gate (advance d.cost a) (toll q) :=
        (tight a d.cost dist_nonneg).1
      have hrec := ih (advance d.cost a) hstep j' hj'
      simp only [List.take_succ_cons, finish, List.length_cons]
      by_cases hlt : j' < bs'.length
      · simpa [hlt, Nat.succ_lt_succ_iff] using hrec
      · have hpos : 0 < bs'.length := htail.nonempty
        have hj_eq : j' = bs'.length := by omega
        subst hj_eq
        have hlast : (({ inGate := p, outGate := q, d := d } : BoundDisk) :: bs')[bs'.length]'(by simp) =
            bs'[bs'.length - 1]'(by omega) := by
          cases bs' with
          | nil => simp at hpos
          | cons b rest => simp
        simpa [hpos, hlast] using hrec

/-- 对任意 `StrictRunSync L xs R bs` 与任意门序号 `j ≤ bs.length`，
    前缀标签满足 `Gate (finish (xs.take j) (flat 0)) (toll (gateAt bs j))`。 -/
theorem strictRunSync_gate_bound {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) (j : ℕ) (hj : j ≤ bs.length) :
    Gate (finish (xs.take j) (flat 0)) (toll (gateAt bs j)) := by
  cases hs with
  | @first v p q ss bs' d _ _ htail =>
    cases j with
    | zero =>
      have hzero : Gate (flat 0) (toll (pole d.leftX)) := by
        intro i; simp [flat, toll, pole]
      simpa [gateAt, finish, BoundDisk.inGate] using hzero
    | succ j' =>
      have hj' : j' ≤ bs'.length := by simp only [List.length_cons] at hj; omega
      have hstep : Gate (advance d.resetLeft.cost (flat 0)) (toll q) :=
        (tight (flat 0) d.resetLeft.cost dist_nonneg).1
      have hrec := strictTailSync_gate_bound htail (advance d.resetLeft.cost (flat 0)) hstep j' hj'
      simp only [gateAt, List.take_succ_cons, finish, List.length_cons]
      by_cases hlt : j' < bs'.length
      · simpa [hlt, Nat.succ_lt_succ_iff] using hrec
      · have hpos : 0 < bs'.length := htail.nonempty
        have hj_eq : j' = bs'.length := by omega
        subst hj_eq
        have hlast : (({ inGate := pole d.leftX, outGate := q, d := d.resetLeft } : BoundDisk) :: bs')[bs'.length]'(by simp) =
            bs'[bs'.length - 1]'(by omega) := by
          cases bs' with
          | nil => simp at hpos
          | cons b rest => simp
        simpa [hpos, hlast] using hrec

/-- **核心定理 2**：对任意 `StrictRunSync L xs R bs` 与任意门 `j ≤ bs.length`，
    前缀半差绝对值 `≤` 半门长。 -/
theorem strictRunSync_abs_halfDiff_le {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) (j : ℕ) (hj : j ≤ bs.length) :
    |halfDiff (finish (xs.take j) (flat 0))| ≤ toll (gateAt bs j) / 2 :=
  (abs_halfDiff_le_iff_gate _ _).mpr (strictRunSync_gate_bound hs j hj)

/-- `j = 0` 处左虚拟门半差精确为零，且左虚拟门半门长为零。 -/
theorem ell_start_eq_zero {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) :
    halfDiff (finish (xs.take 0) (flat 0)) = 0 ∧ toll (gateAt bs 0) / 2 = 0 := by
  have htwo := hs.two_le
  have h0 : gateAt bs 0 = pole L := by
    simp only [gateAt, dite_eq_left (by omega : 0 < bs.length)]
    exact hs.geom_props.2.2.1
  constructor
  · simp [halfDiff, finish, flat]
  · rw [h0]; simp [toll, pole]

/-- `j = bs.length` 处右虚拟门半差精确为零（由 `flat_end`），且右虚拟门半门长为零。 -/
theorem ell_end_eq_zero {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) :
    halfDiff (finish (xs.take bs.length) (flat 0)) = 0 ∧
      toll (gateAt bs bs.length) / 2 = 0 := by
  have htwo := hs.two_le
  have hlen : xs.length = bs.length := by
    rw [← hs.steps_eq, List.length_map]
  have hN : gateAt bs bs.length = pole R := by
    simp only [gateAt, lt_irrefl, dite_false, dite_eq_left (by omega : 0 < bs.length)]
    exact hs.geom_props.2.2.2.2.2.1
  have hrun : StrictRun L xs R := (strictRun_iff_sync).mpr ⟨bs, hs⟩
  have hf := flat_end hrun
  constructor
  · rw [← hlen, List.take_length]
    unfold halfDiff
    linarith
  · rw [hN]; simp [toll, pole]

/-- `BoundDisk` 入口/出口角参数形式：
    `|ℓ_in(j)| ≤ r_j sin b_j` 且 `|ℓ_out(j)| ≤ r_j sin a_j`。 -/
theorem disk_halfDiff_bounds {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) (j : ℕ) (hj : j < bs.length) :
    |halfDiff (finish (xs.take j) (flat 0))| ≤ bs[j].r * sin (halfIn bs[j].d) ∧
    |halfDiff (finish (xs.take (j + 1)) (flat 0))| ≤ bs[j].r * sin (halfOut bs[j].d) := by
  have hin := strictRunSync_abs_halfDiff_le hs j (Nat.le_of_lt hj)
  have hout := strictRunSync_abs_halfDiff_le hs (j + 1) (Nat.succ_le_of_lt hj)
  have hgate_in : gateAt bs j = bs[j].inGate := by simp [gateAt, hj]
  have hgate_out : gateAt bs (j + 1) = bs[j].outGate := by
    by_cases hlt : j + 1 < bs.length
    · simp only [gateAt, dite_eq_left hlt]
      exact (hs.geom_props.2.2.2.2.2.2.2.2.1 j hlt).1.symm
    · have hpos : 0 < bs.length := by omega
      simp only [gateAt, dite_eq_right hlt, dite_eq_left hpos]
      have hidx : bs.length - 1 = j := by omega
      congr 2
  rw [hgate_in, half_toll_start bs[j].d] at hin
  rw [hgate_out, half_toll_stop bs[j].d] at hout
  exact ⟨hin, hout⟩

/-- 门长与 `BoundDisk` 半径正弦的一致性：内部门两侧相等。 -/
theorem gate_half_toll_eq_in {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (_hs : StrictRunSync L xs R bs) (j : ℕ) (hj : j < bs.length) :
    toll (gateAt bs j) / 2 = bs[j].r * sin (halfIn bs[j].d) := by
  simp only [gateAt, dite_eq_left hj]
  exact half_toll_start bs[j].d

theorem gate_half_toll_eq_out {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) (j : ℕ) (hj : j < bs.length) :
    toll (gateAt bs (j + 1)) / 2 = bs[j].r * sin (halfOut bs[j].d) := by
  have hgate_out : gateAt bs (j + 1) = bs[j].outGate := by
    by_cases hlt : j + 1 < bs.length
    · simp only [gateAt, dite_eq_left hlt]
      exact (hs.geom_props.2.2.2.2.2.2.2.2.1 j hlt).1.symm
    · have hpos : 0 < bs.length := by omega
      simp only [gateAt, dite_eq_right hlt, dite_eq_left hpos]
      have hidx : bs.length - 1 = j := by omega
      congr 2
  rw [hgate_out]
  exact half_toll_stop bs[j].d

/-! ## 4. 单盘平衡恒等式与 `Lean16D` 实际接口精确对照 -/

/-- 从 `StrictRunSync` 读出 `xs[j] = bs[j].d.cost`。 -/
theorem step_eq_disk_cost {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) (j : ℕ) (hj : j < bs.length) :
    xs[j]'(by rw [← hs.steps_eq, List.length_map]; exact hj) = bs[j].d.cost := by
  have hsteps := hs.steps_eq
  subst hsteps
  simp [BoundDisk.step]

/-- **单盘平衡标签恒等式**：在平衡链上，第 `j` 个圆盘的实际角参数与前缀半差满足
    `r (φ_out - φ_in) + ℓ(j + 1) - ℓ(j) = 0`。 -/
theorem balanced_disk_balance_eq {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync 0 xs 1 bs) (hbal : price xs = total xs)
    (j : ℕ) (hj : j < bs.length) :
    bs[j].d.r * (phiOut bs[j].d - phiIn bs[j].d) +
      halfDiff (finish (xs.take (j + 1)) (flat 0)) -
      halfDiff (finish (xs.take j) (flat 0)) = 0 := by
  have hrun : StrictRun 0 xs 1 := (strictRun_iff_sync).mpr ⟨bs, hs⟩
  have hlen : j < xs.length := by rw [← hs.steps_eq, List.length_map]; exact hj
  have ht := balanced_tag_step hrun hbal j hlen true
  have hf := balanced_tag_step hrun hbal j hlen false
  have hcost := step_eq_disk_cost hs j hj
  rw [hcost] at ht hf
  have hr := rail_costs_eq_mean_pm_d bs[j].d
  unfold halfDiff
  linarith [hr.1, hr.2.1]

/-- **单盘均轨长恒等式**：在平衡链上，前缀均值增量精确等于 `r (b - a)`。 -/
theorem balanced_disk_mean_step {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync 0 xs 1 bs) (hbal : price xs = total xs)
    (j : ℕ) (hj : j < bs.length) :
    meanTag (finish (xs.take (j + 1)) (flat 0)) -
      meanTag (finish (xs.take j) (flat 0)) =
      bs[j].r * (halfIn bs[j].d - halfOut bs[j].d) := by
  have hrun : StrictRun 0 xs 1 := (strictRun_iff_sync).mpr ⟨bs, hs⟩
  have hlen : j < xs.length := by rw [← hs.steps_eq, List.length_map]; exact hj
  have ht := balanced_tag_step hrun hbal j hlen true
  have hf := balanced_tag_step hrun hbal j hlen false
  have hcost := step_eq_disk_cost hs j hj
  rw [hcost] at ht hf
  have hr := rail_costs_eq_mean_pm_d bs[j].d
  unfold meanTag BoundDisk.r
  linarith [hr.2.2.1]

/-- **与 `Lean15D.diskBalanceResidual` 的精确偏差公式**：
    在平衡链上，任意符号序列 `σ : ℕ → Bool` 的 `diskBalanceResidual` 精确等于
    出口门饱和偏差减去入口门饱和偏差。 -/
theorem diskBalanceResidual_eq_slack_diff {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync 0 xs 1 bs) (hbal : price xs = total xs)
    (σ : ℕ → Bool) (j : ℕ) (hj : j < bs.length) :
    diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d =
      (signVal (σ (j + 1)) * (bs[j].r * sin (halfOut bs[j].d)) -
        halfDiff (finish (xs.take (j + 1)) (flat 0))) -
      (signVal (σ j) * (bs[j].r * sin (halfIn bs[j].d)) -
        halfDiff (finish (xs.take j) (flat 0))) := by
  have hb := balanced_disk_balance_eq hs hbal j hj
  unfold diskBalanceResidual BoundDisk.r
  linarith

/-- 每道门处的**未饱和**条件：前缀半差严格落在开区间 `(-toll/2, toll/2)` 内。 -/
def UnsaturatedAt {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (_hs : StrictRunSync L xs R bs) (j : ℕ) : Prop :=
  |halfDiff (finish (xs.take j) (flat 0))| < toll (gateAt bs j) / 2

/-- 每道门处的**饱和**条件：前缀半差达到边界 `± toll / 2`。 -/
def SaturatedAt {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (_hs : StrictRunSync L xs R bs) (σ : Bool) (j : ℕ) : Prop :=
  halfDiff (finish (xs.take j) (flat 0)) = signVal σ * (toll (gateAt bs j) / 2)

/-- 每道门满足 `SaturatedAt` 或 `UnsaturatedAt`（排中律）。 -/
theorem gate_saturated_or_unsaturated {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) (j : ℕ) (hj : j ≤ bs.length) :
    (∃ σ : Bool, SaturatedAt hs σ j) ∨ UnsaturatedAt hs j := by
  have hle := strictRunSync_abs_halfDiff_le hs j hj
  rcases hle.eq_or_lt with heq | hlt
  · left
    rcases le_or_gt 0 (halfDiff (finish (xs.take j) (flat 0))) with hnn | hneg
    · refine ⟨true, ?_⟩
      unfold SaturatedAt
      rw [abs_of_nonneg hnn] at heq
      simp [heq]
    · refine ⟨false, ?_⟩
      unfold SaturatedAt
      rw [abs_of_neg hneg] at heq
      simp [signVal]
      linarith
  · right
    exact hlt

/-- **对接 `Lean16D` 前提构造**：
    若平衡链所有内部门（`0 < j < bs.length`）均饱和，则存在门符号序列 `σ : ℕ → Bool`
    同时满足 `Lean16D.strictRunSync_saturated_upper_bound` 的全部平衡前提：
    `hσ_start`、`hσ_end` 与 `hbal : ∀ j, diskBalanceResidual (σ j) (σ (j+1)) bs[j].d = 0`。 -/
theorem balanced_saturated_gives_lean16D_hyps {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync 0 xs 1 bs) (hbal : price xs = total xs)
    (hsat : ∀ j, 0 < j → j < bs.length → ∃ b : Bool, SaturatedAt hs b j) :
    ∃ σ : ℕ → Bool,
      σ 0 = σ 1 ∧
      σ (bs.length - 1) = σ bs.length ∧
      (∀ j (hj : j < bs.length),
        diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0) ∧
      (∀ j (hj : j < bs.length),
        halfDiff (finish (xs.take j) (flat 0)) =
          signVal (σ j) * (bs[j].r * sin (halfIn bs[j].d))) ∧
      (∀ j (hj : j < bs.length),
        halfDiff (finish (xs.take (j + 1)) (flat 0)) =
          signVal (σ (j + 1)) * (bs[j].r * sin (halfOut bs[j].d))) := by
  have htwo : 2 ≤ bs.length := hs.two_le
  classical
  let σ : ℕ → Bool := fun j =>
    if h1 : 0 < j then
      if h2 : j < bs.length then Classical.choose (hsat j h1 h2)
      else Classical.choose (hsat (bs.length - 1) (by omega) (by omega))
    else Classical.choose (hsat 1 (by omega) (by omega))
  have hσ_start : σ 0 = σ 1 := by
    simp only [σ, lt_irrefl, dite_false, Nat.zero_lt_one, dite_true,
      dite_eq_left (by omega : 1 < bs.length)]
  have hσ_end : σ (bs.length - 1) = σ bs.length := by
    simp only [σ, dite_eq_left (by omega : 0 < bs.length - 1),
      dite_eq_left (by omega : bs.length - 1 < bs.length),
      dite_eq_left (by omega : 0 < bs.length), lt_irrefl, dite_false]
  have hsat_all : ∀ j (hj : j ≤ bs.length), SaturatedAt hs (σ j) j := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0
      unfold SaturatedAt
      have he := ell_start_eq_zero hs
      rw [he.1, he.2, mul_zero]
    · by_cases hlt : j < bs.length
      · have hσj : σ j = Classical.choose (hsat j (by omega) hlt) := by
          simp [σ, Nat.pos_of_ne_zero h0, hlt]
        rw [hσj]
        exact Classical.choose_spec (hsat j (by omega) hlt)
      · have hjeq : j = bs.length := by omega
        subst hjeq
        unfold SaturatedAt
        have he := ell_end_eq_zero hs
        rw [he.1, he.2, mul_zero]
  have hin_eq : ∀ j (hj : j < bs.length),
      halfDiff (finish (xs.take j) (flat 0)) =
        signVal (σ j) * (bs[j].r * sin (halfIn bs[j].d)) := by
    intro j hj
    have h := hsat_all j (Nat.le_of_lt hj)
    unfold SaturatedAt at h
    rw [gate_half_toll_eq_in hs j hj] at h
    exact h
  have hout_eq : ∀ j (hj : j < bs.length),
      halfDiff (finish (xs.take (j + 1)) (flat 0)) =
        signVal (σ (j + 1)) * (bs[j].r * sin (halfOut bs[j].d)) := by
    intro j hj
    have h := hsat_all (j + 1) (Nat.succ_le_of_lt hj)
    unfold SaturatedAt at h
    rw [gate_half_toll_eq_out hs j hj] at h
    exact h
  have hres : ∀ j (hj : j < bs.length),
      diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0 := by
    intro j hj
    rw [diskBalanceResidual_eq_slack_diff hs hbal σ j hj, hin_eq j hj, hout_eq j hj]
    ring
  exact ⟨σ, hσ_start, hσ_end, hres, hin_eq, hout_eq⟩

/-- **直接输出 `Lean16D` 所需未饱和条件（或直接放电 `Lean16D` 平衡前提）的二择一定理**：
    给定 `StrictRun 0 xs 1` 与 `price xs = total xs`，必有同步圆盘链 `bs` 满足：
    - 逐步 `advance` 无裁剪；
    - 每门前缀半差绝对值 `≤` 半门长；
    - **二择一**：
      - 左支：存在 `σ : ℕ → Bool` 精确满足 `Lean16D.strictRunSync_saturated_upper_bound` 的全部
        平衡标签前提（`hσ_start`, `hσ_end`, `hbal`）；
      - 右支：存在严格未饱和内部门 `0 < j < bs.length`（即 `|ℓ_j| < toll (gateAt bs j) / 2`），
        并附正余量 `0 < toll (gateAt bs j) / 2 - |ℓ_j|`（这就是与 `Lean16D` 接口对照下的精确缺口）。 -/
theorem balanced_strictRun_sat_or_unsat {xs : List Step}
    (h : StrictRun 0 xs 1) (hbal : price xs = total xs) :
    ∃ (bs : List BoundDisk) (hs : StrictRunSync 0 xs 1 bs),
      (∀ (j : ℕ) (hj : j < xs.length) (i : Bool),
        advance xs[j] (finish (xs.take j) (flat 0)) i =
          finish (xs.take j) (flat 0) i + xs[j].rail i) ∧
      (∀ (j : ℕ) (_hj : j ≤ bs.length),
        |halfDiff (finish (xs.take j) (flat 0))| ≤ toll (gateAt bs j) / 2) ∧
      ((∃ σ : ℕ → Bool,
          σ 0 = σ 1 ∧
          σ (bs.length - 1) = σ bs.length ∧
          (∀ j (hj : j < bs.length),
            diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0)) ∨
        (∃ j : ℕ, 0 < j ∧ j < bs.length ∧
          UnsaturatedAt hs j ∧
          0 < toll (gateAt bs j) / 2 - |halfDiff (finish (xs.take j) (flat 0))|)) := by
  obtain ⟨bs, hs⟩ := strictRun_iff_sync.mp h
  refine ⟨bs, hs,
    fun j hj i => balanced_advance_eq_take h hbal j hj i,
    fun j hj => strictRunSync_abs_halfDiff_le hs j hj,
    ?_⟩
  by_cases hsat : ∀ j, 0 < j → j < bs.length → ∃ b : Bool, SaturatedAt hs b j
  · left
    obtain ⟨σ, h1, h2, h3, _, _⟩ := balanced_saturated_gives_lean16D_hyps hs hbal hsat
    exact ⟨σ, h1, h2, h3⟩
  · right
    push Not at hsat
    obtain ⟨j, hj0, hj1, hnsat⟩ := hsat
    refine ⟨j, hj0, hj1, ?_, ?_⟩
    · rcases gate_saturated_or_unsaturated hs j (Nat.le_of_lt hj1) with ⟨b, hb⟩ | hu
      · exact (hnsat b hb).elim
      · exact hu
    · rcases gate_saturated_or_unsaturated hs j (Nat.le_of_lt hj1) with ⟨b, hb⟩ | hu
      · exact (hnsat b hb).elim
      · exact sub_pos.mpr hu

/-- 直接串联 `Lean16D.strictRunSync_saturated_upper_bound`：
    当平衡链同时满足全链内部门饱和及势函数条件 (i)/(ii)/(iii) 时，直接导出 `total xs ≤ U ∧ price xs ≤ U`。 -/
theorem balanced_saturated_upper_bound {U : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync 0 xs 1 bs) (hbal : price xs = total xs)
    (hsat : ∀ j, 0 < j → j < bs.length → ∃ b : Bool, SaturatedAt hs b j)
    (hK : ∀ (σ : ℕ → Bool),
      σ 0 = σ 1 →
      σ (bs.length - 1) = σ bs.length →
      (∀ j (hj : j < bs.length), diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0) →
      (∀ i (hi : i + 1 < (buildSatDisks σ hs).length),
        let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
        let d₂ := (buildSatDisks σ hs)[i + 1]'hi
        K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out) ∧
      (∀ j (hj : j < bs.length),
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
        F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in) ∧
      (∀ j (_hj0 : 0 < j) (hj1 : j + 1 < bs.length),
        σ j ≠ σ (j + 1) →
        let d := (buildSatDisks σ hs)[j]'(by rw [buildSatDisks_length]; omega)
        d.g_out = -d.g_in - (sin d.b + sin d.a) →
        (∃ α : ℝ, 0 < α ∧ α < d.b ∧ d.a ≤ α ∧
          α + sin α = d.b - sin d.b ∧
          d.g_out + sin d.a = (-d.g_in - (d.b - α)) + sin α) →
        Z_inv d.b d.g_in d.y_in = signVal (σ j) * cos bs[j].a →
        Z_inv d.a d.g_out d.y_out = signVal (σ (j + 1)) * cos bs[j].a →
        F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in)) :
    total xs ≤ U ∧ price xs ≤ U := by
  obtain ⟨σ, h1, h2, h3, _, _⟩ := balanced_saturated_gives_lean16D_hyps hs hbal hsat
  obtain ⟨hK_gate, hK_same, hK_switch⟩ := hK σ h1 h2 h3
  have hres := strictRunSync_saturated_upper_bound σ hs h1 h2 h3 hK_gate hK_same hK_switch
  simpa [total] using hres

/-! ## 5. 负测试：纯代数平衡不蕴含门饱和 -/

/-- 对称双步链：`rail = (1, 1)`、`gate = 2`。
    满足 `price = total = 2` 且两步两轨均无裁剪，但中间门半差 `ℓ₁ = 0 < 1 = gate / 2` 严格未饱和。
    说明“平衡 → 饱和”不能仅由代数递推导出，确实需要几何松弛门排除。 -/
theorem counterexample_balanced_not_saturated :
    let s : Step := { rail := fun _ => 1, gate := 2 }
    let xs : List Step := [s, s]
    price xs = total xs ∧
    (∀ (j : ℕ) (hj : j < xs.length) (i : Bool),
      advance xs[j] (finish (xs.take j) (flat 0)) i =
        finish (xs.take j) (flat 0) i + xs[j].rail i) ∧
    |halfDiff (finish (xs.take 1) (flat 0))| < s.gate / 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [price, total, finish, advance, flat]
  · intro j hj i
    have hcases : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hcases with rfl | rfl <;> simp [finish, advance, flat]
  · simp [halfDiff, finish, advance, flat]

/-! ## 6. 公理审计 -/

#print axioms abs_halfDiff_le_iff_gate
#print axioms two_mul_total_eq_sum_rails
#print axioms finish_lt_sum_rail_of_clipped
#print axioms balanced_advance_eq_general
#print axioms balanced_advance_eq
#print axioms balanced_advance_eq_take
#print axioms balanced_no_clip_ineq
#print axioms balanced_finish_take_eq_sum_rail
#print axioms balanced_finish_prefix_eq_sum_rail
#print axioms balanced_tag_step
#print axioms strictRunSync_gate_bound
#print axioms strictRunSync_abs_halfDiff_le
#print axioms ell_start_eq_zero
#print axioms ell_end_eq_zero
#print axioms disk_halfDiff_bounds
#print axioms gate_half_toll_eq_in
#print axioms gate_half_toll_eq_out
#print axioms step_eq_disk_cost
#print axioms balanced_disk_balance_eq
#print axioms balanced_disk_mean_step
#print axioms diskBalanceResidual_eq_slack_diff
#print axioms gate_saturated_or_unsaturated
#print axioms balanced_saturated_gives_lean16D_hyps
#print axioms balanced_strictRun_sat_or_unsat
#print axioms balanced_saturated_upper_bound
#print axioms counterexample_balanced_not_saturated

end

end DT.Lean18P
