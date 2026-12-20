import Radius
import Lean16C

/-!
# Lean17A：从 `StrictRun 0 xs 1` 构造同一见证的 `StrictRunSync`、`ChainRec` 与 `BoundedStrictFamily` 入选判据

本模块在独立命名空间 `DT.Lean17A` 内完成第十七轮 A 组任务：
1. 定义 `diskRecOfBound (b : BoundDisk) : DiskRec := DiskRec.ofDiskData b.d`，
   逐项证明 `r`、`x`、`a`、`src`、`dst`、`step`、`leftX`、`rightX` 严格相等；
2. 由 `StrictTailSync` / `StrictRunSync` 直接结构归纳构造 `ChainRec (bs.map diskRecOfBound) (pole L) (pole R)`，
   证明 `ds.map DiskRec.step = xs`、`ds.map DiskRec.r = bs.map BoundDisk.r`、
   严格中心序 `(ds.map DiskRec.x).Pairwise (· < ·)`、开区间 `L < d.x ∧ d.x < R` 以及正性界 `0 < d.r ∧ 0 < d.a ∧ d.a < π`；
3. 主定理 `sync_and_chainRec_of_strictRun` / `sync_and_chainRec_of_strictRun_unit`：
   从任意 `StrictRun L xs R`（特化 `StrictRun 0 xs 1`）构造**同一见证**的 `bs : List BoundDisk` 与 `ds : List DiskRec`，
   同时满足 `StrictRunSync`、`ChainRec`、逐项半径相等、严格中心序与开区间条件；
4. 定义纯步序列平均轨长总和 `stepsMeanSum xs`，证明在 `StrictRunSync` 下与 `chainMeanSum bs` 严格相等，
   对接 `DT.Radius.all_disks` 与 `DT.Radius.all_disks_sum`，给出 `DT.Lean16C.BoundedStrictFamily N B` 的多种入选判据
   （显式半径界判据、`chainMeanSum` 判据、纯 `xs` 的 `stepsMeanSum` 判据、无条件自入选判据以及门长+均值 `H, M` 判据），
   且全程保留同一见证。

本模块不修改上游任何文件，不含 `sorry`、自定义公理或 `native_decide`。
-/

namespace DT.Lean17A

open Real
open DT.Ladder
open DT.Ladder.Lean15A
open DT.Lean15E
open DT.Lean16B
open DT.Lean16C
open DT.Radius

noncomputable section

/-! ## 1. `BoundDisk` 到 `DiskRec` 的逐项保真转换 -/

/-- 由同步链中的单个 `BoundDisk` 构造对应 `DiskRec`（底层直接使用同一个 `b.d`）。 -/
def diskRecOfBound (b : BoundDisk) : DiskRec :=
  DiskRec.ofDiskData b.d

@[simp] theorem diskRecOfBound_r (b : BoundDisk) : (diskRecOfBound b).r = b.r := rfl

@[simp] theorem diskRecOfBound_x (b : BoundDisk) : (diskRecOfBound b).x = b.x := rfl

@[simp] theorem diskRecOfBound_a (b : BoundDisk) : (diskRecOfBound b).a = b.a := rfl

@[simp] theorem diskRecOfBound_leftX (b : BoundDisk) : (diskRecOfBound b).leftX = b.leftX := rfl

@[simp] theorem diskRecOfBound_rightX (b : BoundDisk) : (diskRecOfBound b).rightX = b.rightX := rfl

@[simp] theorem diskRecOfBound_src (b : BoundDisk) : (diskRecOfBound b).src = b.inGate :=
  DiskRec.ofDiskData_src b.d

@[simp] theorem diskRecOfBound_dst (b : BoundDisk) : (diskRecOfBound b).dst = b.outGate :=
  DiskRec.ofDiskData_dst b.d

@[simp] theorem diskRecOfBound_step (b : BoundDisk) : (diskRecOfBound b).step = b.step :=
  DiskRec.ofDiskData_step_eq b.d

theorem diskRecs_map_step_eq (bs : List BoundDisk) :
    (bs.map diskRecOfBound).map DiskRec.step = bs.map BoundDisk.step := by
  simp [List.map_map, Function.comp_def]

theorem diskRecs_map_r_eq (bs : List BoundDisk) :
    (bs.map diskRecOfBound).map DiskRec.r = bs.map BoundDisk.r := by
  simp [List.map_map, Function.comp_def]

theorem diskRecs_map_x_eq (bs : List BoundDisk) :
    (bs.map diskRecOfBound).map DiskRec.x = bs.map BoundDisk.x := by
  simp [List.map_map, Function.comp_def]

theorem diskRecs_r_getElem_eq (bs : List BoundDisk) (j : ℕ) (hj : j < bs.length) :
    ((bs.map diskRecOfBound)[j]'(by simp [hj])).r = bs[j].r := by
  simp

/-! ## 2. 由 `StrictTailSync` / `StrictRunSync` 构造同一见证的 `ChainRec` 与有序性 -/

/-- 由 `StrictTailSync x p ss R bs` 直接结构归纳构造 `ChainRec (bs.map diskRecOfBound) p (pole R)`。 -/
theorem chainRec_of_strictTailSync {x R : ℝ} {p : Sites} {ss : List Step} {bs : List BoundDisk}
    (h : StrictTailSync x p ss R bs) :
    ChainRec (bs.map diskRecOfBound) p (pole R) := by
  induction h with
  | @last x' p' q' d _ _ =>
    simp only [List.map_singleton]
    have hs := diskRecOfBound_src ⟨p', pole d.rightX, d.resetRight⟩
    have hd := diskRecOfBound_dst ⟨p', pole d.rightX, d.resetRight⟩
    have hc := ChainRec.one (diskRecOfBound ⟨p', pole d.rightX, d.resetRight⟩)
    rwa [hs, hd] at hc
  | @next x' v p' q' ss' bs' d _ _ _ _ ih =>
    simp only [List.map_cons]
    have hs := diskRecOfBound_src ⟨p', q', d⟩
    have hd := diskRecOfBound_dst ⟨p', q', d⟩
    have htail : ChainRec (bs'.map diskRecOfBound) (diskRecOfBound ⟨p', q', d⟩).dst (pole v) := by
      rwa [hd]
    have hc := ChainRec.cons (diskRecOfBound ⟨p', q', d⟩) htail
    rwa [hs] at hc

/-- 由 `StrictRunSync L ss R bs` 直接构造同一见证的 `ChainRec (bs.map diskRecOfBound) (pole L) (pole R)`。 -/
theorem chainRec_of_strictRunSync {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) :
    ChainRec (bs.map diskRecOfBound) (pole L) (pole R) := by
  cases h with
  | @first _ p q ss' bs' d _ _ htail =>
    simp only [List.map_cons]
    have htail_rec : ChainRec (bs'.map diskRecOfBound) q (pole R) :=
      chainRec_of_strictTailSync htail
    have hs := diskRecOfBound_src ⟨pole d.leftX, q, d.resetLeft⟩
    have hd := diskRecOfBound_dst ⟨pole d.leftX, q, d.resetLeft⟩
    have htail_rec' :
        ChainRec (bs'.map diskRecOfBound) (diskRecOfBound ⟨pole d.leftX, q, d.resetLeft⟩).dst (pole R) := by
      rwa [hd]
    have hc := ChainRec.cons (diskRecOfBound ⟨pole d.leftX, q, d.resetLeft⟩) htail_rec'
    rwa [hs] at hc

/-- 同步链上各圆盘横坐标严格递增。 -/
theorem strictRunSync_x_pairwise_lt {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) :
    (bs.map BoundDisk.x).Pairwise (· < ·) := by
  have hord := h.geom_props.2.2.2.2.2.2.2.2.2
  have hmid : (bs.map BoundDisk.ctr).Pairwise (fun a b => a 0 < b 0) :=
    (List.pairwise_append.mp (List.pairwise_cons.mp hord).2).1
  rw [List.pairwise_map] at hmid ⊢
  refine hmid.imp ?_
  intro a b hab
  exact hab

/-- 同步链对应的 `DiskRec` 列表横坐标严格递增。 -/
theorem diskRecs_x_pairwise_lt_of_strictRunSync {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) :
    ((bs.map diskRecOfBound).map DiskRec.x).Pairwise (· < ·) := by
  rw [diskRecs_map_x_eq]
  exact strictRunSync_x_pairwise_lt h

/-- 同步链对应的 `DiskRec` 列表圆心均严格落在 `(L, R)` 内。 -/
theorem diskRecs_x_mem_Ioo_of_strictRunSync {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) :
    ∀ d ∈ bs.map diskRecOfBound, L < d.x ∧ d.x < R := by
  have hbox := (strictRunSync_in_box h).2
  intro d hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
  simpa using (hbox b hb).1

/-- 同步链对应的 `DiskRec` 列表均满足 `0 < d.r ∧ 0 < d.a ∧ d.a < π`。 -/
theorem diskRecs_pos_bounds_of_strictRunSync {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) :
    ∀ d ∈ bs.map diskRecOfBound, 0 < d.r ∧ 0 < d.a ∧ d.a < π := by
  have hdeg := h.geom_props.2.2.2.2.2.2.2.1
  intro d hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hj' := hdeg j hj
  simpa using ⟨hj'.1, hj'.2.1, hj'.2.2.1⟩

/-! ## 3. 主构造定理：从 `StrictRun` 构造同一见证的 `StrictRunSync` 与 `ChainRec` -/

/-- 一般端点主定理：从任意 `StrictRun L xs R` 构造**同一见证**的 `bs : List BoundDisk` 与
    `ds : List DiskRec`，同时满足 `StrictRunSync`、`ChainRec`、步列表相等、逐项半径相等、
    严格中心序、开区间 `(L, R)` 以及正半径/开半角界。 -/
theorem sync_and_chainRec_of_strictRun {L R : ℝ} {xs : List Step}
    (h : StrictRun L xs R) :
    ∃ (bs : List BoundDisk) (ds : List DiskRec),
      StrictRunSync L xs R bs ∧
      ds = bs.map diskRecOfBound ∧
      ds.length = bs.length ∧
      bs.length = xs.length ∧
      ChainRec ds (pole L) (pole R) ∧
      ds.map DiskRec.step = xs ∧
      ds.map DiskRec.r = bs.map BoundDisk.r ∧
      (∀ (j : ℕ) (hj : j < bs.length) (hjd : j < ds.length), ds[j].r = bs[j].r) ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, L < d.x ∧ d.x < R) ∧
      (∀ d ∈ ds, 0 < d.r ∧ 0 < d.a ∧ d.a < π) := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  let ds := bs.map diskRecOfBound
  refine ⟨bs, ds, hs, rfl, by simp [ds], hs.length_eq,
    chainRec_of_strictRunSync hs, ?_, diskRecs_map_r_eq bs, ?_,
    diskRecs_x_pairwise_lt_of_strictRunSync hs,
    diskRecs_x_mem_Ioo_of_strictRunSync hs,
    diskRecs_pos_bounds_of_strictRunSync hs⟩
  · rw [diskRecs_map_step_eq]
    exact hs.steps_eq
  · intro j hj _
    exact diskRecs_r_getElem_eq bs j hj

/-- 归一化主定理（`L = 0, R = 1`）：从 `StrictRun 0 xs 1` 构造同一见证的
    `StrictRunSync 0 xs 1 bs` 与 `ChainRec ds (pole 0) (pole 1)`，保持半径逐项相等。 -/
theorem sync_and_chainRec_of_strictRun_unit {xs : List Step}
    (h : StrictRun 0 xs 1) :
    ∃ (bs : List BoundDisk) (ds : List DiskRec),
      StrictRunSync 0 xs 1 bs ∧
      ds = bs.map diskRecOfBound ∧
      ds.length = bs.length ∧
      bs.length = xs.length ∧
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = xs ∧
      ds.map DiskRec.r = bs.map BoundDisk.r ∧
      (∀ (j : ℕ) (hj : j < bs.length) (hjd : j < ds.length), ds[j].r = bs[j].r) ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, 0 < d.r ∧ 0 < d.a ∧ d.a < π) :=
  sync_and_chainRec_of_strictRun h

/-! ## 4. 纯步序列 `stepsMeanSum` 与 `BoundedStrictFamily` 入选判据 -/

/-- 步序列的两轨平均长度总和（仅依赖 `xs : List Step`，不依赖具体见证）。 -/
def stepsMeanSum (xs : List Step) : ℝ :=
  (xs.map fun s => (s.rail true + s.rail false) / 2).sum

theorem chainMeanSum_eq_stepsMeanSum {L R : ℝ} {xs : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L xs R bs) :
    chainMeanSum bs = stepsMeanSum xs := by
  have hsteps : bs.map BoundDisk.step = xs := hs.steps_eq
  rw [← hsteps]
  unfold chainMeanSum stepsMeanSum meanCost
  simp [List.map_map, Function.comp_def, BoundDisk.step]

theorem stepsMeanSum_nonneg_of_strictRun {L R : ℝ} {xs : List Step}
    (h : StrictRun L xs R) :
    0 ≤ stepsMeanSum xs := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  rw [← chainMeanSum_eq_stepsMeanSum hs]
  exact chainMeanSum_nonneg bs

/-- 由 `StrictRun 0 xs 1` 和 `DT.Radius.all_disks_sum` 直接得到同一见证上每个 `DiskRec` 的半径界。 -/
theorem strictRun_unit_radius_le_stepsMeanSum {xs : List Step}
    (h : StrictRun 0 xs 1) :
    ∃ (bs : List BoundDisk) (ds : List DiskRec),
      StrictRunSync 0 xs 1 bs ∧
      ds = bs.map diskRecOfBound ∧
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = xs ∧
      ds.map DiskRec.r = bs.map BoundDisk.r ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, d.r ≤ 2 + 2 * stepsMeanSum xs) := by
  obtain ⟨bs, ds, hs, hds, hlen1, _, hc, hstep, hr_eq, hr_pt, hord, hint, _⟩ :=
    sync_and_chainRec_of_strictRun_unit h
  have hrad := all_disks_sum hs
  have hsum := chainMeanSum_eq_stepsMeanSum hs
  refine ⟨bs, ds, hs, hds, hc, hstep, hr_eq, hord, hint, ?_⟩
  intro d hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  have hjb : j < bs.length := by omega
  have heq : ds[j].r = bs[j].r := hr_pt j hjb hj
  rw [heq]
  have hjr := hrad j hjb
  linarith

/-- 入选判据 1（显式同步见证与逐项半径界）：
    若 `StrictRunSync 0 xs 1 bs` 且每盘半径 `≤ B`，则 `xs ∈ BoundedStrictFamily N B`
    （并给出保留逐项半径相等的同一见证 `ds = bs.map diskRecOfBound`）。 -/
theorem mem_boundedStrictFamily_of_strictRunSync {N : ℕ} {B : ℝ} {xs : List Step}
    {bs : List BoundDisk}
    (hs : StrictRunSync 0 xs 1 bs)
    (hlen : xs.length = N)
    (hB : ∀ (j : ℕ) (hj : j < bs.length), bs[j].r ≤ B) :
    xs ∈ BoundedStrictFamily N B := by
  refine ⟨hlen, strictRun_of_strictRunSync hs, bs.map diskRecOfBound,
    chainRec_of_strictRunSync hs, ?_,
    diskRecs_x_pairwise_lt_of_strictRunSync hs,
    diskRecs_x_mem_Ioo_of_strictRunSync hs, ?_⟩
  · rw [diskRecs_map_step_eq]
    exact hs.steps_eq
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    have hjb : j < bs.length := by simpa using hj
    rw [diskRecs_r_getElem_eq bs j hjb]
    exact hB j hjb

/-- 入选判据 2（对接 `DT.Radius.all_disks_sum` 的 `chainMeanSum` 判据）。 -/
theorem mem_boundedStrictFamily_of_chainMeanSum {N : ℕ} {B : ℝ} {xs : List Step}
    {bs : List BoundDisk}
    (hs : StrictRunSync 0 xs 1 bs)
    (hlen : xs.length = N)
    (hB : 2 + 2 * chainMeanSum bs ≤ B) :
    xs ∈ BoundedStrictFamily N B := by
  apply mem_boundedStrictFamily_of_strictRunSync hs hlen
  intro j hj
  have := all_disks_sum hs j hj
  linarith

/-- 入选判据 3（纯 `xs` 判据）：
    仅从 `StrictRun 0 xs 1`、`xs.length = N` 及 `2 + 2 * stepsMeanSum xs ≤ B` 即可入选 `BoundedStrictFamily N B`。 -/
theorem mem_boundedStrictFamily_of_strictRun_meanSum {N : ℕ} {B : ℝ} {xs : List Step}
    (h : StrictRun 0 xs 1)
    (hlen : xs.length = N)
    (hB : 2 + 2 * stepsMeanSum xs ≤ B) :
    xs ∈ BoundedStrictFamily N B := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  apply mem_boundedStrictFamily_of_chainMeanSum hs hlen
  rwa [chainMeanSum_eq_stepsMeanSum hs]

/-- 入选判据 3'（同步返回同一见证的加强版）。 -/
theorem mem_boundedStrictFamily_with_same_witness {N : ℕ} {B : ℝ} {xs : List Step}
    (h : StrictRun 0 xs 1)
    (hlen : xs.length = N)
    (hB : 2 + 2 * stepsMeanSum xs ≤ B) :
    xs ∈ BoundedStrictFamily N B ∧
    ∃ (bs : List BoundDisk) (ds : List DiskRec),
      StrictRunSync 0 xs 1 bs ∧
      ds = bs.map diskRecOfBound ∧
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = xs ∧
      ds.map DiskRec.r = bs.map BoundDisk.r ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, d.r ≤ B) := by
  obtain ⟨bs, ds, hs, hds, hc, hstep, hr_eq, hord, hint, hrad⟩ :=
    strictRun_unit_radius_le_stepsMeanSum h
  have hradB : ∀ d ∈ ds, d.r ≤ B := fun d hd => (hrad d hd).trans hB
  exact ⟨⟨hlen, h, ds, hc, hstep, hord, hint, hradB⟩,
    bs, ds, hs, hds, hc, hstep, hr_eq, hord, hint, hradB⟩

/-- 入选判据 4（无条件自入选判据）：
    任意 `StrictRun 0 xs 1` 无条件落入 `BoundedStrictFamily xs.length (2 + 2 * stepsMeanSum xs)`。 -/
theorem mem_boundedStrictFamily_self {xs : List Step} (h : StrictRun 0 xs 1) :
    xs ∈ BoundedStrictFamily xs.length (2 + 2 * stepsMeanSum xs) :=
  mem_boundedStrictFamily_of_strictRun_meanSum h rfl le_rfl

/-- 入选判据 5（对接 `DT.Radius.all_disks` 的统一门长与均值判据）：
    给定非负 `H` 满足每步门长 `s.gate / 2 ≤ H`、每步平均轨长 `(s.rail true + s.rail false) / 2 ≤ M`，
    且 `2 + 3 * H + M / 2 ≤ B`，则 `xs ∈ BoundedStrictFamily N B`。 -/
theorem mem_boundedStrictFamily_of_gate_mean {N : ℕ} {H M B : ℝ} {xs : List Step}
    (h : StrictRun 0 xs 1)
    (hlen : xs.length = N)
    (hH : 0 ≤ H)
    (hgates : ∀ s ∈ xs, s.gate / 2 ≤ H)
    (hmeans : ∀ s ∈ xs, (s.rail true + s.rail false) / 2 ≤ M)
    (hB : 2 + 3 * H + M / 2 ≤ B) :
    xs ∈ BoundedStrictFamily N B := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  obtain ⟨_, hsteps, hin0, _, _, _, _, _, hadj, _⟩ := hs.geom_props
  have hgate_in : ∀ (j : ℕ) (hj : j < bs.length), toll bs[j].inGate / 2 ≤ H := by
    intro j hj
    cases j with
    | zero =>
      rw [hin0]
      simp [toll, pole, hH]
    | succ k =>
      have hk : k + 1 < bs.length := hj
      have hkx : k < xs.length := by rw [← hs.length_eq]; omega
      have hshare : bs[k].outGate = bs[k + 1].inGate := (hadj k hk).1
      rw [← hshare]
      have hstep_k : bs[k].step = xs[k]'hkx := by
        simpa [BoundDisk.step] using (hs.step_getElem k (by omega)).symm
      have hgk : toll bs[k].outGate = (xs[k]'hkx).gate := by
        rw [← hstep_k]; rfl
      rw [hgk]
      exact hgates (xs[k]'hkx) (List.getElem_mem hkx)
  have hmean_in : ∀ (j : ℕ) (hj : j < bs.length),
      (bs[j].d.cost.rail true + bs[j].d.cost.rail false) / 2 ≤ M := by
    intro j hj
    have hjx : j < xs.length := by rw [← hs.length_eq]; exact hj
    have hstep_j : bs[j].d.cost = xs[j]'hjx :=
      (hs.step_getElem j hj).symm
    rw [hstep_j]
    exact hmeans (xs[j]'hjx) (List.getElem_mem hjx)
  apply mem_boundedStrictFamily_of_strictRunSync hs hlen
  intro j hj
  have hjr := all_disks hs hH hgate_in hmean_in j hj
  linarith

#print axioms diskRecOfBound_r
#print axioms diskRecOfBound_step
#print axioms chainRec_of_strictTailSync
#print axioms chainRec_of_strictRunSync
#print axioms strictRunSync_x_pairwise_lt
#print axioms diskRecs_x_pairwise_lt_of_strictRunSync
#print axioms diskRecs_x_mem_Ioo_of_strictRunSync
#print axioms diskRecs_pos_bounds_of_strictRunSync
#print axioms sync_and_chainRec_of_strictRun
#print axioms sync_and_chainRec_of_strictRun_unit
#print axioms chainMeanSum_eq_stepsMeanSum
#print axioms stepsMeanSum_nonneg_of_strictRun
#print axioms strictRun_unit_radius_le_stepsMeanSum
#print axioms mem_boundedStrictFamily_of_strictRunSync
#print axioms mem_boundedStrictFamily_of_chainMeanSum
#print axioms mem_boundedStrictFamily_of_strictRun_meanSum
#print axioms mem_boundedStrictFamily_with_same_witness
#print axioms mem_boundedStrictFamily_self
#print axioms mem_boundedStrictFamily_of_gate_mean

end
end DT.Lean17A
