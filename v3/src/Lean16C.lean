import Lean15E

open Real Filter Topology
open DT.Ladder
open DT.Lean15E

namespace DT.Lean16C
noncomputable section

/-! # Lean16C：紧致性——零半径分离子链的合法路线拼回、轴上重合终端与 `Boundary` 零半径分支消去

本模块在独立命名空间 `DT.Lean16C` 内，基于 `Lean15E.normalized_strictRun_limit_and_zero_radius`
与 `Lean05/Lean/{Extremum,Padding,Pieces,Thin,Clean,Strict}`，完成以下形式化工作：

1. **轴上重合终端（零跨度子链 `l = m`）的零费用合法 `Pieces` 路线**
   - `tape_coincident_pieces` / `zero_length_chain_pieces` / `zero_length_chain_price_zero`：
     对任意 `L : Legal`、`N : ℕ`、`i j : Bool`，只要 `ChainRec ds (pole l) (pole l)`，
     就有 `Pieces L N 0 (ds.map DiskRec.step) i j 0` 且 `price (ds.map DiskRec.step) = 0`，
     **无需任何 `Pieces.block`**（仅用 `free`、`cross`、`glue`）。
   - `counterexample_coincident_no_single_sameRail`：构造 4 盘显式反例（所有盘 `r = 1 > 0`），
     说明 `ChainRec ds (pole 0) (pole 0)` 并不保证单轨全零（`¬ SameRail _ true ∧ ¬ SameRail _ false`），
     因此必须在内部重合极点 `pole l` 处使用 `Pieces.cross` + `Pieces.glue`。

2. **纯几何实现谓词 `StrictOrSingleRealizes` 与 `AsChain` 合法性**
   - `StrictOrSingleRealizes ys D`：仅含两支纯几何实现——`StrictRun L ys R`（`R - L = D`）
     或单盘 `DiskData (pole 0) (pole D)`（不含任何伸缩上界不等式）。
   - `smallerBound_of_strictRun_ih`：仅凭 `π / 2 ≤ U` 与严格链长度 `< N` 的归纳假设，
     即可导出 `SmallerBound (AsChain StrictOrSingleRealizes) N U`。
   - `single_nondegenerate_not_strictRun`：证明 `StrictRun` 不会有长度 `1` 的链，
     说明单盘分支在 `Pieces` 的 `Erase` 结构下是必要的。

3. **保 `Erase` 的去零轨与合共心压缩，以及任意更短 `ChainRec` 的 `Pieces` 路线**
   - `erase_zero_with_erase` 与 `compress_tape_with_erase`：加强 `Thin.erase_zero` / `Thin.compress_tape`，
     同时输出 `Erase (xs.map Tile.bill) (ys.map Tile.bill)`。
   - `tape_true_pieces_strictOrSingle` / `tape_false_pieces_strictOrSingle` /
     `chainRec_shorter_pieces_strictOrSingle`：
     对任意 `ds.length < N`、弱中心有序的 `ChainRec ds (pole l) (pole r)`，
     构造完整的 `Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i j (r - l)`
     （重合端点处完全不调用 `block`）。

4. **零半径切分、价格可加性与 `Extremum.Boundary` 零半径分支消去**
   - `price_split_at_zero_step` / `zero_radius_chain_price_split`：
     `price (pre ++ ⟨flat 0, 0⟩ :: post) = price pre + price post`。
   - `zero_radius_pieces_strictOrSingle`：对含零半径盘、定长 `N` 的 `ChainRec ds (pole 0) (pole 1)`
     （涵盖 `d.x = 0`、`d.x = 1` 与 `0 < d.x < 1`，以及 `pre = []` / `post = []` / 非空重合终端），
     无条件构造 `∃ i j, Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i j 1`。
   - `zero_radius_chain_strict_subviolation`：超标链含零半径盘时必有一侧非空更短子链超标
     （左终端重合 `d.x = l` 时必为右侧超标；右终端重合 `d.x = r` 时必为左侧超标）。
   - `normalized_strictRun_limit_zero_radius_strictOrSingle`：升级 `Lean15E` 端到端主定理。
   - `boundary_zero_radius_discharged` & `extremum_zero_radius_branch_eliminated`：
     将零半径分支从 `Extremum.Boundary` / `Padding.attained_walk` 中完全消去；
     显式保留未证前提（统一半径界 `B` 与全正半径边界情形 `NonZeroRadiusBoundary`）。
-/

/-! ## 一、轴上重合终端（`l = m`）的零费用合法 `Pieces` 路线 -/

theorem exitGate_append (xs ys : List Step) (g : ℝ) :
    exitGate (xs ++ ys) g = exitGate ys (exitGate xs g) := by
  induction xs generalizing g with
  | nil => rfl
  | cons s ss ih => exact ih s.gate

theorem exitGate_eq_of_tape {mode : Bool} {ys : List Tile} {p q : Port}
    (h : Tape mode ys p q) : exitGate (ys.map Tile.bill) p.g = q.g := by
  induction h with
  | single d =>
    simp only [List.map_singleton, exitGate, Tile.bill, DiskData.cost, Port.g, toll]
  | cons d _ _ ih =>
    simp only [List.map_cons, exitGate]
    have hg : d.bill.gate = d.dst.g := by
      simp only [Tile.bill, DiskData.cost, Port.g, toll]
    rw [hg]; exact ih

theorem exitGate_eq_zero_of_chain_pole {ds : List DiskRec} {p : Sites} {r : ℝ}
    (h : ChainRec ds p (pole r)) (g : ℝ) :
    exitGate (ds.map DiskRec.step) g = 0 := by
  have hne : ds.map DiskRec.step ≠ [] := by
    intro he; exact h.ne_nil (List.map_eq_nil_iff.mp he)
  exact exitGate_eq_zero_of_last_zero _ g hne h.last_gate_zero_of_pole

theorem flip_pieces_at_zero_entry {L : Legal} {N : ℕ} {xs : List Step} {i j : Bool} {D : ℝ}
    (h : Pieces L N 0 xs i j D) : Pieces L N 0 xs (!i) j D := by
  have hcr : Pieces L N 0 ([] : List Step) (!i) i 0 := by
    have := Pieces.cross (L := L) (N := N) (g := 0) (xs := []) (i := !i) le_rfl
      (by intro s hs; simp at hs)
    simpa [Bool.not_not] using this
  have hgl := Pieces.glue hcr h
  simpa [exitGate] using hgl

theorem flip_pieces_at_zero_exit {L : Legal} {N : ℕ} {g D : ℝ} {xs : List Step} {i j : Bool}
    (h : Pieces L N g xs i j D) (hex : exitGate xs g = 0) :
    Pieces L N g xs i (!j) D := by
  have hcr : Pieces L N (exitGate xs g) ([] : List Step) j (!j) 0 := by
    rw [hex]
    exact Pieces.cross le_rfl (by intro s hs; simp at hs)
  have hgl := Pieces.glue h hcr
  simpa using hgl

theorem tape_true_split_lt_mark {ys : List Tile} {p q : Port} {j : Bool}
    (t : Tape true ys p q) (hp : SplitGate p.pt) (hq : Mark q j) :
    atX p.pt < q.pt j 0 := by
  induction t with
  | single d =>
    have hsp : OpenPort d.src := by
      intro i; cases i; exact hp.2.ne; exact hp.1.ne'
    have hR : d.dst.pt j = d.cell.R := d.cell.last_of_open hq hsp
    have hlt := (d.bounds.1 hp).2
    rw [hR]; change atX d.src.pt < d.d.rightX; exact hlt
  | @cons d m rest op tail ih =>
    have hsd : SplitGate d.dst.pt := d.d.stop_sign (op rfl)
    have hord := (d.d.ordered_axis hp hsd).1
    exact lt_of_le_of_lt hord (ih hsd hq)

theorem tape_true_single_of_same_mark_x {ys : List Tile} {p q : Port} {i j : Bool}
    (t : Tape true ys p q) (hp : Mark p i) (hq : Mark q j) (heq : p.pt i 0 = q.pt j 0) :
    ∃ d : Tile, ys = [d] ∧ p = d.src ∧ q = d.dst := by
  cases t with
  | single d => exact ⟨d, rfl, rfl, rfl⟩
  | @cons d m rest op tail =>
    have hL : d.src.pt i = d.cell.L := d.cell.first_of_open hp (op rfl)
    have hsd : SplitGate d.dst.pt := d.d.stop_sign (op rfl)
    have h1 : d.d.leftX < atX d.dst.pt := (d.bounds.2 hsd).1
    have h2 : atX d.dst.pt < q.pt j 0 := tape_true_split_lt_mark tail hsd hq
    have hL0 : d.src.pt i 0 = d.d.leftX := by
      rw [hL]; rfl
    linarith

theorem single_tile_coincident_pieces {L : Legal} {N : ℕ} {d : Tile} {i j : Bool}
    (hp : Mark d.src i) (hq : Mark d.dst j) (heq : d.src.pt i 0 = d.dst.pt j 0) :
    ∃ k₁ k₂, d.src.pt k₁ = d.src.pt i ∧ d.dst.pt k₂ = d.dst.pt j ∧
      Pieces L N d.src.g [d.bill] k₁ k₂ 0 := by
  have hpts_eq : d.src.pt i = d.dst.pt j := by
    apply PiLp.ext; intro k; fin_cases k
    · exact heq
    · exact hp.1.trans hq.1.symm
  have hLR : d.cell.L 0 ≤ d.cell.R 0 := d.cell.lr
  rcases hLR.eq_or_lt with hdeg | hlt
  · -- 退化圆盘截面：d.d.leftX = d.d.rightX，即 r * sin a = 0
    have hrsin : d.d.r * sin d.d.a = 0 := by
      change d.d.x - d.d.r * sin d.d.a = d.d.x + d.d.r * sin d.d.a at hdeg
      linarith
    rcases mul_eq_zero.mp hrsin with hr0 | hsin0
    · -- r = 0
      have hsrc_pole : d.src.pt = pole d.d.x := by
        funext k; apply PiLp.ext; intro c; fin_cases c <;>
          simp [d.d.start, xyArc, pole, hr0]
      have hdst_pole : d.dst.pt = pole d.d.x := by
        funext k; apply PiLp.ext; intro c; fin_cases c <;>
          simp [d.d.stop, xyArc, pole, hr0]
      refine ⟨i, i, rfl, ?_, Pieces.free ?_⟩
      · simp [hdst_pole, pole]
      · intro s hs
        have hsd := List.mem_singleton.mp hs; subst hsd
        change d.d.r * (d.d.v i - d.d.u i) = 0
        simp [hr0]
    · -- sin a = 0, a ∈ [0, π] => a = 0 或 a = π
      have ha_cases : d.d.a = 0 ∨ d.d.a = π := by
        by_contra hne; push Not at hne
        have hpos : 0 < d.d.a := lt_of_le_of_ne d.d.ha hne.1.symm
        have hltpi : d.d.a < π := lt_of_le_of_ne d.d.bound hne.2
        exact (sin_pos_of_pos_of_lt_pi hpos hltpi).ne' hsin0
      rcases ha_cases with ha0 | hapi
      · have hu_t : d.d.u true = 0 := by
          have h1 := d.d.lo true; have h2 := (d.d.order true).trans (d.d.hi true)
          simp [radian, ha0] at h1 h2; linarith
        have hv_t : d.d.v true = 0 := by
          have h1 := (d.d.lo true).trans (d.d.order true); have h2 := d.d.hi true
          simp [radian, ha0] at h1 h2; linarith
        have hx_eq : d.d.x = d.src.pt i 0 := by
          have hlor := d.cell.left_or_right hp
          have hlx : d.cell.L 0 = d.d.x := by change d.d.x - d.d.r * sin d.d.a = d.d.x; simp [ha0]
          have hrx : d.cell.R 0 = d.d.x := by change d.d.x + d.d.r * sin d.d.a = d.d.x; simp [ha0]
          rcases hlor with h | h <;> rw [h]
          · exact hlx.symm
          · exact hrx.symm
        refine ⟨true, true, ?_, ?_, Pieces.free ?_⟩
        · apply PiLp.ext; intro c; fin_cases c
          · rw [d.d.start true]; simp [xyArc, hu_t, hx_eq]
          · rw [d.d.start true]; simp [xyArc, radian, ha0, hu_t]; exact hp.1.symm
        · apply PiLp.ext; intro c; fin_cases c
          · rw [d.d.stop true]; simp [xyArc, hv_t, hx_eq, heq]
          · rw [d.d.stop true]; simp [xyArc, radian, ha0, hv_t]; exact hq.1.symm
        · intro s hs
          have hsd := List.mem_singleton.mp hs; subst hsd
          change d.d.r * (d.d.v true - d.d.u true) = 0
          simp [hu_t, hv_t]
      · have hu_f : d.d.u false = 0 := by
          have h1 := d.d.lo false; have h2 := (d.d.order false).trans (d.d.hi false)
          simp [radian, hapi] at h1 h2; linarith
        have hv_f : d.d.v false = 0 := by
          have h1 := (d.d.lo false).trans (d.d.order false); have h2 := d.d.hi false
          simp [radian, hapi] at h1 h2; linarith
        have hx_eq : d.d.x = d.src.pt i 0 := by
          have hlor := d.cell.left_or_right hp
          have hlx : d.cell.L 0 = d.d.x := by change d.d.x - d.d.r * sin d.d.a = d.d.x; simp [hapi]
          have hrx : d.cell.R 0 = d.d.x := by change d.d.x + d.d.r * sin d.d.a = d.d.x; simp [hapi]
          rcases hlor with h | h <;> rw [h]
          · exact hlx.symm
          · exact hrx.symm
        refine ⟨false, false, ?_, ?_, Pieces.free ?_⟩
        · apply PiLp.ext; intro c; fin_cases c
          · rw [d.d.start false]; simp [xyArc, hu_f, hx_eq]
          · rw [d.d.start false]; simp [xyArc, radian, hapi, hu_f]; exact hp.1.symm
        · apply PiLp.ext; intro c; fin_cases c
          · rw [d.d.stop false]; simp [xyArc, hv_f, hx_eq, heq]
          · rw [d.d.stop false]; simp [xyArc, radian, hapi, hv_f]; exact hq.1.symm
        · intro s hs
          have hsd := List.mem_singleton.mp hs; subst hsd
          change d.d.r * (d.d.v false - d.d.u false) = 0
          simp [hu_f, hv_f]
  · -- 非退化截面：d.cell.L 0 < d.cell.R 0
    rcases d.cell.left_or_right hp with hL | hR
    · -- 两端都在 L
      have hdstL : d.dst.pt j = d.cell.L := hpts_eq.symm.trans hL
      rcases d.cell.last j hq.1 with hab | hc0
      · have hbj : d.cell.b j = 0 := by linarith [d.cell.ha j, d.cell.hb j]
        have hst : d.src.pt j = d.dst.pt j := d.cell.still j hbj
        refine ⟨j, j, hst.trans hpts_eq.symm, rfl, Pieces.free ?_⟩
        intro s hs
        have hsd := List.mem_singleton.mp hs; subst hsd
        exact hbj
      · have hdstR := d.cell.finish_point j hc0
        have := congrArg (fun z : P => z 0) (hdstL.symm.trans hdstR)
        linarith
    · -- 两端都在 R
      have hdstR : d.dst.pt j = d.cell.R := hpts_eq.symm.trans hR
      rcases d.cell.first i hp.1 with ha0 | hbc
      · have hsrcL := d.cell.start_point i ha0
        have := congrArg (fun z : P => z 0) (hsrcL.symm.trans hR)
        linarith
      · have hbi : d.cell.b i = 0 := by linarith [d.cell.hb i, d.cell.hc i]
        have hst : d.src.pt i = d.dst.pt i := d.cell.still i hbi
        refine ⟨i, i, rfl, hst.symm.trans hpts_eq, Pieces.free ?_⟩
        intro s hs
        have hsd := List.mem_singleton.mp hs; subst hsd
        exact hbi

/-- 任意 `Tape false` 只要首尾轴上标记点横坐标相同，就存在纯 `free`/`cross`/`glue` 的零费用合法路线 -/
theorem tape_coincident_pieces {L : Legal} {N : ℕ} {ys : List Tile} {p q : Port} {i j : Bool}
    (t : Tape false ys p q) (hp : Mark p i) (hq : Mark q j) (heq : p.pt i 0 = q.pt j 0) :
    ∃ k₁ k₂, p.pt k₁ = p.pt i ∧ q.pt k₂ = q.pt j ∧
      Pieces L N p.g (ys.map Tile.bill) k₁ k₂ 0 := by
  induction ys using WellFounded.induction (measure (fun s : List Tile => s.length)).wf
    generalizing p q i j with
  | h ys ih =>
    rcases splitTape t with htrue | ⟨a, b, r, m, happ, ha, hb, hm⟩
    · obtain ⟨d, rfl, rfl, rfl⟩ := tape_true_single_of_same_mark_x htrue hp hq heq
      exact single_tile_coincident_pieces hp hq heq
    · have hA := List.length_pos_iff.mpr ha.ne
      have hB := List.length_pos_iff.mpr hb.ne
      have hltA : a.length < ys.length := by rw [happ, List.length_append]; omega
      have hltB : b.length < ys.length := by rw [happ, List.length_append]; omega
      have hle1 : p.pt i 0 ≤ r.pt m 0 := tape_false_mark_le ha hp hm
      have hle2 : r.pt m 0 ≤ q.pt j 0 := tape_false_mark_le hb hm hq
      have hrm : r.pt m 0 = p.pt i 0 := le_antisymm (by linarith) hle1
      obtain ⟨k₁, k₂, hk₁, hk₂, hpa⟩ := ih a hltA ha hp hm hrm.symm
      obtain ⟨k₃, k₄, hk₃, hk₄, hpb⟩ := ih b hltB hb hm hq (hrm.trans heq)
      have hexA : exitGate (a.map Tile.bill) p.g = r.g := exitGate_eq_of_tape ha
      refine ⟨k₁, k₄, hk₁, hk₄, ?_⟩
      rw [happ, List.map_append]
      by_cases hmatch : k₂ = k₃
      · subst hmatch
        have hgl := Pieces.glue hpa (hexA.symm ▸ hpb)
        simpa using hgl
      · have hflip : k₃ = !k₂ := by cases k₂ <;> cases k₃ <;> simp_all
        have hr_eq : r.pt true = r.pt false := by
          have he := hk₂.trans hk₃.symm
          rw [hflip] at he
          cases k₂
          · exact he.symm
          · exact he
        have hrg0 : r.g = 0 := by unfold Port.g; rw [hr_eq, dist_self]
        have hpa' : Pieces L N p.g (a.map Tile.bill) k₁ k₃ 0 := by
          rw [hflip]
          exact flip_pieces_at_zero_exit hpa (hexA.trans hrg0)
        have hgl := Pieces.glue hpa' (hexA.symm ▸ hpb)
        simpa using hgl

/-- 轴上重合终端主定理：任意 `ChainRec ds (pole l) (pole l)` 都有零费用合法 `Pieces` 路线
    （对任意 `L : Legal`、`N : ℕ`、`i j : Bool`，不调用 `Pieces.block`） -/
theorem zero_length_chain_pieces {L : Legal} {N : ℕ} {l : ℝ} {ds : List DiskRec}
    (hc : ChainRec ds (pole l) (pole l)) (i j : Bool) :
    Pieces L N 0 (ds.map DiskRec.step) i j 0 := by
  have zero : Gate (flat 0) (toll (pole l)) := by intro k; simp [flat, toll, pole]
  obtain ⟨ts, hz, chain, cost, _, _⟩ := get_tape hc.toMeasured (flat 0) zero
  let A := portOf (pole l) (flat 0) zero
  let B := portOf (pole l) (finish (ds.map DiskRec.step) (flat 0)) hz
  have mA : Mark A true := ⟨rfl, fun _ _ => le_rfl⟩
  have mB : Mark B true := ⟨rfl, fun _ _ => le_rfl⟩
  obtain ⟨k₁, k₂, _, _, hp⟩ := tape_coincident_pieces (L := L) (N := N) chain mA mB rfl
  have hgA : A.g = 0 := by simp [A, Port.g, portOf, pole]
  rw [hgA, cost] at hp
  have hp1 : Pieces L N 0 (ds.map DiskRec.step) i k₂ 0 := by
    by_cases h : i = k₁
    · rwa [h]
    · have : i = !k₁ := by cases i <;> cases k₁ <;> simp_all
      rw [this]; exact flip_pieces_at_zero_entry hp
  by_cases h2 : j = k₂
  · rwa [h2]
  · have : j = !k₂ := by cases j <;> cases k₂ <;> simp_all
    rw [this]
    exact flip_pieces_at_zero_exit hp1 (exitGate_eq_zero_of_chain_pole hc 0)

theorem step_list_price_nonneg {ss : List Step} (hg : ∀ s ∈ ss, 0 ≤ s.gate)
    (hr : ∀ s ∈ ss, ∀ i, 0 ≤ s.rail i) : 0 ≤ price ss := by
  have aux : ∀ (ys : List Step) (p : Pair), (∀ s ∈ ys, 0 ≤ s.gate) →
      (∀ s ∈ ys, ∀ i, 0 ≤ s.rail i) → (∀ i, 0 ≤ p i) → ∀ i, 0 ≤ finish ys p i := by
    intro ys
    induction ys with
    | nil => intro p _ _ hp i; exact hp i
    | cons s ss ih =>
      intro p hg' hr' hp
      apply ih (advance s p)
        (fun t ht => hg' t (List.mem_cons_of_mem _ ht))
        (fun t ht => hr' t (List.mem_cons_of_mem _ ht))
      intro i
      exact le_min (add_nonneg (hp i) (hr' s (by simp) i))
        (add_nonneg (add_nonneg (hp (!i)) (hr' s (by simp) (!i))) (hg' s (by simp)))
  have h := aux ss (flat 0) hg hr (fun _ => le_rfl)
  exact le_min (h true) (h false)

theorem chainRec_steps_rail_nonneg {ds : List DiskRec} {p q : Sites} (_h : ChainRec ds p q) :
    ∀ s ∈ ds.map DiskRec.step, ∀ i, 0 ≤ s.rail i := by
  intro s hs i
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hs
  exact d.step_rail_nonneg i

/-- 任意轴上重合终端链 `ChainRec ds (pole l) (pole l)` 的最短路费用必精确为 `0` -/
theorem zero_length_chain_price_zero {l : ℝ} {ds : List DiskRec}
    (hc : ChainRec ds (pole l) (pole l)) :
    price (ds.map DiskRec.step) = 0 := by
  let L0 : Legal := fun _ _ _ _ => False
  have hsm : SmallerBound L0 0 1 := by
    intro _ _ _ _ _ hf; exact hf.elim
  have hle : price (ds.map DiskRec.step) ≤ 0 := by
    have := decomposed_bound (zero_length_chain_pieces (L := L0) (N := 0) hc true true)
      le_rfl hsm hc.steps_gate_nonneg
    simpa using this
  have hge : 0 ≤ price (ds.map DiskRec.step) :=
    step_list_price_nonneg hc.steps_gate_nonneg (chainRec_steps_rail_nonneg hc)
  exact le_antisymm hle hge

/-- 必要性反例：存在 4 盘链 `ChainRec ds (pole 0) (pole 0)`（每盘 `r = 1 > 0`），
    两轨均非全零（`¬ SameRail _ true ∧ ¬ SameRail _ false`），但 `price = 0` 且对任意 `L, N, i, j`
    均可由 `free`/`cross`/`glue` 给出零费用 `Pieces` 路线。 -/
theorem counterexample_coincident_no_single_sameRail :
    ∃ ds : List DiskRec,
      ChainRec ds (pole 0) (pole 0) ∧
      (∀ d ∈ ds, 0 < d.r) ∧
      ¬ SameRail (ds.map DiskRec.step) true ∧
      ¬ SameRail (ds.map DiskRec.step) false ∧
      price (ds.map DiskRec.step) = 0 ∧
      (∀ (L : Legal) (N : ℕ) (i j : Bool), Pieces L N 0 (ds.map DiskRec.step) i j 0) := by
  let d1 : DiskRec := {
    x := 0, r := 1, a := π, hr := by norm_num, ha := pi_pos.le, bound := le_rfl,
    u := fun i => if i then -π else 0,
    v := flat 0,
    lo := fun i => by cases i <;> simp [radian],
    order := fun i => by cases i <;> simp [flat, pi_pos.le],
    hi := fun i => by cases i <;> simp [radian, flat, pi_pos.le]
  }
  let d2 : DiskRec := {
    x := 0, r := 1, a := π, hr := by norm_num, ha := pi_pos.le, bound := le_rfl,
    u := flat 0,
    v := fun i => if i then π else 0,
    lo := fun i => by cases i <;> simp [radian, flat, pi_pos.le],
    order := fun i => by cases i <;> simp [flat, pi_pos.le],
    hi := fun i => by cases i <;> simp [radian]
  }
  let d3 : DiskRec := {
    x := 0, r := 1, a := 0, hr := by norm_num, ha := le_rfl, bound := pi_pos.le,
    u := fun i => if i then 0 else -π,
    v := flat 0,
    lo := fun i => by cases i <;> simp [radian],
    order := fun i => by cases i <;> simp [flat, pi_pos.le],
    hi := fun i => by cases i <;> simp [radian, flat, pi_pos.le]
  }
  let d4 : DiskRec := {
    x := 0, r := 1, a := 0, hr := by norm_num, ha := le_rfl, bound := pi_pos.le,
    u := flat 0,
    v := fun i => if i then 0 else π,
    lo := fun i => by cases i <;> simp [radian, flat, pi_pos.le],
    order := fun i => by cases i <;> simp [flat, pi_pos.le],
    hi := fun i => by cases i <;> simp [radian]
  }
  have hd1_src : d1.src = pole 0 := by
    funext i; apply PiLp.ext; intro k; cases i <;> fin_cases k <;>
      simp [d1, DiskRec.src, xyArc, pole, radian]
  have hd12 : d1.dst = d2.src := by
    funext i; apply PiLp.ext; intro k; cases i <;> fin_cases k <;>
      simp [d1, d2, DiskRec.src, DiskRec.dst, xyArc, radian]
  have hd2_dst : d2.dst = pole 0 := by
    funext i; apply PiLp.ext; intro k; cases i <;> fin_cases k <;>
      simp [d2, DiskRec.dst, xyArc, pole, radian]
  have hd3_src : d3.src = pole 0 := by
    funext i; apply PiLp.ext; intro k; cases i <;> fin_cases k <;>
      simp [d3, DiskRec.src, xyArc, pole, radian]
  have hd34 : d3.dst = d4.src := by
    funext i; apply PiLp.ext; intro k; cases i <;> fin_cases k <;>
      simp [d3, d4, DiskRec.src, DiskRec.dst, xyArc, radian]
  have hd4_dst : d4.dst = pole 0 := by
    funext i; apply PiLp.ext; intro k; cases i <;> fin_cases k <;>
      simp [d4, DiskRec.dst, xyArc, pole, radian]
  have hc : ChainRec [d1, d2, d3, d4] (pole 0) (pole 0) := by
    have h4 : ChainRec [d4] d4.src (pole 0) := by
      have := ChainRec.one d4
      rwa [hd4_dst] at this
    have h3 : ChainRec [d3, d4] (pole 0) (pole 0) := by
      have := ChainRec.cons d3 (by rw [hd34]; exact h4)
      rwa [hd3_src] at this
    have h2 : ChainRec [d2, d3, d4] d2.src (pole 0) :=
      ChainRec.cons d2 (by rw [hd2_dst]; exact h3)
    have h1 := ChainRec.cons d1 (by rw [hd12]; exact h2)
    rwa [hd1_src] at h1
  refine ⟨[d1, d2, d3, d4], hc, ?_, ?_, ?_, zero_length_chain_price_zero hc,
    fun L N i j => zero_length_chain_pieces hc i j⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num [d1, d2, d3, d4]
  · intro ht
    have h := ht d1.step (by simp)
    change (1 : ℝ) * (0 - -π) = 0 at h
    linarith [pi_pos]
  · intro hf
    have h := hf d3.step (by simp)
    change (1 : ℝ) * (0 - -π) = 0 at h
    linarith [pi_pos]

/-! ## 二、纯几何实现谓词 `StrictOrSingleRealizes` 与 `SmallerBound` -/

/-- 纯几何实现谓词（不包含任何伸缩上界）：要么是 `StrictRun L ys R`，要么是单盘 `DiskData (pole 0) (pole D)` -/
def StrictOrSingleRealizes (ys : List Step) (D : ℝ) : Prop :=
  0 ≤ D ∧ (
    (∃ L R, R - L = D ∧ StrictRun L ys R) ∨
    (∃ (p q : Sites) (d : DiskData p q), ys = [d.cost] ∧ p = pole 0 ∧ q = pole D)
  )

theorem single_disk_price_le {D : ℝ} {p q : Sites} (d : DiskData p q)
    (hp : p = pole 0) (hq : q = pole D) (_hD : 0 ≤ D) :
    price [d.cost] ≤ (π / 2) * D := by
  have zero : Gate (flat 0) (toll p) := by intro i; rw [hp]; simp [flat, toll, pole]
  have f := tight (flat 0) d.cost d.ok_step.1
  let t : Tile := ⟨portOf p (flat 0) zero, portOf q (finish [d.cost] (flat 0)) f.1, d, f⟩
  have ml : Mark t.src true := by
    show (portOf p (flat 0) zero).pt true 1 = 0 ∧
      ∀ k, (portOf p (flat 0) zero).pt k 1 = 0 →
        (portOf p (flat 0) zero).pt true 0 ≤ (portOf p (flat 0) zero).pt k 0
    simp only [portOf, hp, pole, xy0, xy1]; exact ⟨trivial, fun _ _ => le_rfl⟩
  have mr : Mark t.dst true := by
    show (portOf q (finish [d.cost] (flat 0)) f.1).pt true 1 = 0 ∧
      ∀ k, (portOf q (finish [d.cost] (flat 0)) f.1).pt k 1 = 0 →
        (portOf q (finish [d.cost] (flat 0)) f.1).pt true 0 ≤
          (portOf q (finish [d.cost] (flat 0)) f.1).pt k 0
    simp only [portOf, hq, pole, xy0, xy1]; exact ⟨trivial, fun _ _ => le_rfl⟩
  have hrun := t.cell.short_run ml mr
  have hsub : t.dst.pt true 0 - t.src.pt true 0 = D := by
    change q true 0 - p true 0 = D; rw [hp, hq]; simp [pole]
  have hlab : t.dst.lab true - t.src.lab true = finish [d.cost] (flat 0) true := by
    change finish [d.cost] (flat 0) true - (flat 0) true = _
    simp [flat]
  rw [hsub, hlab] at hrun
  exact (min_le_left _ _).trans hrun

/-- `StrictRun` 长度 `< N` 的归纳假设 + `π / 2 ≤ U` 自动推出 `SmallerBound (AsChain StrictOrSingleRealizes) N U` -/
theorem smallerBound_of_strictRun_ih {N : ℕ} {U : ℝ}
    (hu : π / 2 ≤ U)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L)) :
    SmallerBound (AsChain StrictOrSingleRealizes) N U := by
  apply from_shorter
  intro ys D hlen ⟨hD, hcase⟩
  rcases hcase with ⟨L, R, hRL, hsr⟩ | ⟨p, q, d, rfl, hp, hq⟩
  · rw [← hRL]; exact ih L R ys hsr hlen
  · exact (single_disk_price_le d hp hq hD).trans (mul_le_mul_of_nonneg_right hu hD)

/-- 说明单盘分支为何不能直接并入 `StrictRun`：任何 `StrictRun` 长度至少为 `2` -/
theorem single_nondegenerate_not_strictRun (s : Step) (L R : ℝ) : ¬ StrictRun L [s] R := by
  intro h
  obtain ⟨ds, _, hstep, _, _, _, hlen⟩ := StrictRun_to_chainRec h
  have : ds.length = 1 := by
    have := congrArg List.length hstep
    simpa using this
  omega

/-! ## 三、保 `Erase` 的 `erase_zero` 与 `compress_tape` 及更短 `ChainRec` 的 `Pieces` 构造 -/

theorem erase_cons (s : Step) {xs ys : List Step} (h : Erase xs ys) :
    Erase (s :: xs) (s :: ys) := by
  induction h with
  | same => exact .same _
  | one a u v b => exact .one (s :: a) u v b
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem erase_drop_zero_left {s t : Step} (hs : ∀ i, s.rail i = 0) (rest : List Step) :
    Erase (s :: t :: rest) (t :: rest) := by
  have hm : merge s t = t := by
    cases s with | mk sr sg =>
    cases t with | mk tr tg =>
    unfold merge; simp only at hs ⊢
    congr 1; funext i; simp [hs i]
  have h := Erase.one [] s t rest
  simpa [hm] using h

theorem erase_drop_zero_right (s : Step) {t : Step}
    (ht : ∀ i, t.rail i = 0) (hg : t.gate = s.gate) (rest : List Step) :
    Erase (s :: t :: rest) (s :: rest) := by
  have hm : merge s t = s := by
    cases s with | mk sr sg =>
    cases t with | mk tr tg =>
    unfold merge; simp only at ht hg ⊢
    congr 1
    funext i; simp [ht i]
  have h := Erase.one [] s t rest
  simpa [hm] using h

/-- 把一串零轨、末门等于 `s.gate` 的尾段全部并入 `s` -/
theorem erase_absorb_zero_tail (s : Step) {zs : List Step}
    (hz : ∀ t ∈ zs, ∀ i, t.rail i = 0)
    (hg : ∀ t, zs.getLast? = some t → t.gate = s.gate) :
    Erase (s :: zs) [s] := by
  induction zs with
  | nil => exact .same _
  | cons u us ih =>
    cases us with
    | nil => exact erase_drop_zero_right s (hz u (by simp)) (hg u rfl) []
    | cons v vs =>
      have h1 : Erase (s :: u :: v :: vs) (s :: v :: vs) :=
        erase_cons s (erase_drop_zero_left (hz u (by simp)) vs)
      exact .trans h1 (ih
        (fun t ht => hz t (List.mem_cons_of_mem _ ht))
        (fun t ht => hg t (by simpa [List.getLast?_cons_cons] using ht)))

/-- 保 `Erase` 的 `erase_zero`：去掉零轨瓦片同时维持 `Erase (xs.map Tile.bill) (ys.map Tile.bill)` -/
theorem erase_zero_with_erase {xs : List Tile} {p q : Port}
    (h : Tape true xs p q) (back : ∀ t ∈ xs, Back t) :
    (p = q ∧ ∀ t ∈ xs, ∀ i, t.bill.rail i = 0) ∨
    ∃ ys : List Tile,
      Erase (xs.map Tile.bill) (ys.map Tile.bill) ∧
      ys.Sublist xs ∧
      Tape true ys p q ∧
      (∀ t ∈ ys, Reduced t) := by
  induction h with
  | single d =>
    by_cases ok : Reduced d
    · exact .inr ⟨[d], .same _, List.Sublist.refl _, .single d, by simpa using ok⟩
    · have hno := Classical.not_not.mp ok
      have hz : ∀ i, d.bill.rail i = 0 := fun i => by simp [Tile.bill, DiskData.cost, hno]
      exact .inl ⟨tile_eq d (back d (by simp)) ok, fun t ht => by
        have := List.mem_singleton.mp ht; subst this; exact hz⟩
  | @cons d r ss op tail ih =>
    rcases ih (fun t ht => back t (List.mem_cons_of_mem _ ht)) with ⟨eq, hzr⟩ | ⟨ys, her, sub, chain, all⟩
    · subst r
      by_cases ok : Reduced d
      · have hlast : ∀ t : Step, (ss.map Tile.bill).getLast? = some t → t.gate = d.bill.gate := by
          have aux : ∀ {w : List Tile} {u v : Port}, Tape true w u v →
              ∀ t, (w.map Tile.bill).getLast? = some t → t.gate = v.g := by
            intro w u v tw
            induction tw with
            | single z =>
              intro t ht
              simp only [List.map_singleton, List.getLast?_singleton, Option.some.injEq] at ht
              subst ht; rfl
            | cons z _ tl ihl =>
              intro t ht
              have hne : List.map Tile.bill _ ≠ [] := fun he => tl.ne (List.map_eq_nil_iff.mp he)
              simp only [List.map_cons, List.getLast?_cons_of_ne_nil hne] at ht
              exact ihl t ht
          intro t ht; exact aux tail t ht
        have habs : Erase (d.bill :: ss.map Tile.bill) [d.bill] :=
          erase_absorb_zero_tail d.bill
            (fun t ht => by
              obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
              exact hzr z hz)
            hlast
        exact .inr ⟨[d], habs, by simp, .single d, by simpa using ok⟩
      · have hno := Classical.not_not.mp ok
        have hz : ∀ i, d.bill.rail i = 0 := fun i => by simp [Tile.bill, DiskData.cost, hno]
        refine .inl ⟨tile_eq d (back d (by simp)) ok, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | mem
        · exact hz
        · exact hzr t mem
    · by_cases ok : Reduced d
      · exact .inr ⟨d :: ys, erase_cons d.bill her, sub.cons_cons _,
          .cons d op chain, by simpa using And.intro ok all⟩
      · have hno := Classical.not_not.mp ok
        have hz : ∀ i, d.bill.rail i = 0 := fun i => by simp [Tile.bill, DiskData.cost, hno]
        have e := tile_eq d (back d (by simp)) ok
        cases ys with
        | nil => exact (chain.ne rfl).elim
        | cons y rest =>
          have h1 : Erase (d.bill :: ss.map Tile.bill) (d.bill :: y.bill :: rest.map Tile.bill) :=
            erase_cons d.bill her
          have h2 : Erase (d.bill :: y.bill :: rest.map Tile.bill) (y.bill :: rest.map Tile.bill) :=
            erase_drop_zero_left hz (rest.map Tile.bill)
          exact .inr ⟨y :: rest, .trans h1 h2, sub.cons _, by rw [e]; exact chain, all⟩

/-- 同 `Thin.combine`，额外导出融合费用 `u.bill = merge d.bill t.bill` -/
theorem combine_with_cost (d t : Tile) (link : d.dst = t.src) (openD : OpenPort d.dst)
    (tie : d.d.x = t.d.x) (good : Reduced d) :
    ∃ u : Tile, u.src = d.src ∧ u.dst = t.dst ∧ u.d.x = d.d.x ∧ Reduced u ∧
      u.bill = merge d.bill t.bill := by
  cases d with
  | mk p m a h =>
    cases t with
    | mk n q b k =>
      change m = n at link
      subst n
      have split := a.stop_sign openD
      obtain ⟨c, x, eq⟩ := a.fuse b split tie
      have f : Across c.cost p.lab q.lab := by
        rw [eq]
        refine ⟨k.1, ?_⟩
        intro i
        simp only [merge]
        linarith [h.2 i, k.2 i]
      refine ⟨⟨p, q, c, f⟩, rfl, rfl, x, ?_, eq⟩
      intro zero
      change ∀ i, c.u i = c.v i at zero
      apply good
      intro i
      change a.u i = a.v i
      have z : c.cost.rail i = 0 := by simp [DiskData.cost, zero]
      rw [eq] at z
      change a.r * (a.v i - a.u i) + b.r * (b.v i - b.u i) = 0 at z
      have nn := mul_nonneg b.hr (sub_nonneg.mpr (b.order i))
      have pos : 0 < a.r := by
        rcases a.hr.eq_or_lt with e | e
        · have y := split.1
          rw [a.stop] at y
          simp [xyArc, ← e] at y
        · exact e
      by_contra ne
      linarith [mul_pos pos (sub_pos.mpr (lt_of_le_of_ne (a.order i) ne))]

/-- 保 `Erase` 的 `compress_tape`：合并重合圆心同时维持 `Erase (xs.map Tile.bill) (ys.map Tile.bill)` -/
theorem compress_tape_with_erase {xs : List Tile} {p q : Port}
    (h : Tape true xs p q) (weak : Weak xs) (all : ∀ t ∈ xs, Reduced t) :
    ∃ ys : List Tile,
      Erase (xs.map Tile.bill) (ys.map Tile.bill) ∧
      ys.length ≤ xs.length ∧
      Tape true ys p q ∧
      Strong ys ∧
      OldCenters ys xs ∧
      (∀ t ∈ ys, Reduced t) := by
  induction h with
  | single d =>
    exact ⟨[d], .same _, le_rfl, .single d, by simp [Strong],
      fun t ht => ⟨t, ht, rfl⟩, all⟩
  | @cons d r ss op tail ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp weak
    obtain ⟨ys, her, len, t, st, old, red⟩ :=
      ih rest (fun z hz => all z (List.mem_cons_of_mem _ hz))
    cases ys with
    | nil => exact (t.ne rfl).elim
    | cons b bs =>
      have min : d.d.x ≤ b.d.x := by
        obtain ⟨z, hz, eq⟩ := old b (by simp)
        exact (first z hz).trans_eq eq.symm
      obtain ⟨small, sTail⟩ := List.pairwise_cons.mp st
      have ok := all d (by simp)
      rcases min.eq_or_lt with tie | lt
      · have link {x y : Port} (h : Tape true (b :: bs) x y) : x = b.src := by cases h <;> rfl
        obtain ⟨u, start, stop, hx, gu, hbill⟩ := combine_with_cost d b (link t) (op rfl) tie ok
        have h1 : Erase (d.bill :: ss.map Tile.bill) (d.bill :: b.bill :: bs.map Tile.bill) :=
          erase_cons d.bill her
        have h2 : Erase (d.bill :: b.bill :: bs.map Tile.bill) (u.bill :: bs.map Tile.bill) := by
          simpa [hbill] using Erase.one [] d.bill b.bill (bs.map Tile.bill)
        refine ⟨u :: bs, .trans h1 h2, by simp at len ⊢; omega, ?_, ?_, ?_, ?_⟩
        · rw [← start]; exact replace_first t stop
        · apply List.pairwise_cons.mpr
          exact ⟨fun z hz => by rw [hx, tie]; exact small z hz, sTail⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | mem
          · exact ⟨d, by simp, hx⟩
          obtain ⟨a, ha, e⟩ := old z (List.mem_cons_of_mem _ mem)
          exact ⟨a, List.mem_cons_of_mem _ ha, e⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | mem
          · exact gu
          exact red _ (List.mem_cons_of_mem _ mem)
      · refine ⟨d :: b :: bs, erase_cons d.bill her, by simpa using len, .cons d op t, ?_, ?_,
          by simpa using And.intro ok red⟩
        · apply List.pairwise_cons.mpr
          refine ⟨?_, st⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | mem
          · exact lt
          exact lt.trans (small _ mem)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | mem
          · exact ⟨_, List.mem_cons_self, rfl⟩
          obtain ⟨a, ha, e⟩ := old z mem
          exact ⟨a, List.mem_cons_of_mem _ ha, e⟩

theorem pad_start_of_mark_eq_L {a : Tile} {i : Bool} (h : a.src.pt i = a.cell.L) :
    Pad i a.src.g a.cell.a := by
  refine ⟨a.cell.ha i, ?_⟩
  have hg : a.src.g = dist a.cell.L (a.src.pt (!i)) := by
    unfold Port.g
    cases i <;> simp only [Bool.not_false, Bool.not_true] at h ⊢
    · rw [← h, dist_comm]
    · rw [← h]
  rw [hg]
  exact a.cell.lead (!i)

theorem pad_end_of_mark_eq_R {b : Tile} {j : Bool} (h : b.dst.pt j = b.cell.R) :
    Pad j b.dst.g b.cell.c := by
  refine ⟨b.cell.hc j, ?_⟩
  have hg : b.dst.g = dist b.cell.R (b.dst.pt (!j)) := by
    unfold Port.g
    cases j <;> simp only [Bool.not_false, Bool.not_true] at h ⊢
    · rw [← h, dist_comm]
    · rw [← h]
  rw [hg]
  exact b.cell.trail (!j)

theorem single_tile_pad_and_realize {a : Tile} {i j : Bool}
    (hp : Mark a.src i) (hq : Mark a.dst j) (hlt : a.src.pt i 0 < a.dst.pt j 0) :
    Pad i a.src.g a.cell.a ∧
    Pad j a.dst.g a.cell.c ∧
    StrictOrSingleRealizes (extend [a.bill] a.cell.a a.cell.c) (a.dst.pt j 0 - a.src.pt i 0) := by
  have hsrcL : a.src.pt i = a.cell.L := by
    rcases a.cell.left_or_right hp with hL | hR
    · exact hL
    · rcases a.cell.right_or_left hq with hR' | hL'
      · have := congrArg (fun z : P => z 0) (hR.trans hR'.symm); linarith
      · have := congrArg (fun z : P => z 0) hR
        have := congrArg (fun z : P => z 0) hL'
        linarith [a.cell.lr]
  have hdstR : a.dst.pt j = a.cell.R := by
    rcases a.cell.right_or_left hq with hR | hL
    · exact hR
    · have := congrArg (fun z : P => z 0) hsrcL
      have := congrArg (fun z : P => z 0) hL
      linarith
  have hD : a.dst.pt j 0 - a.src.pt i 0 = a.d.rightX - a.d.leftX := by
    rw [hsrcL, hdstR]; rfl
  let d0 : DiskData (pole a.d.leftX) (pole a.d.rightX) := a.d.resetLeft.resetRight
  have hcost : extend [a.bill] a.cell.a a.cell.c = [d0.cost] := by
    simp only [extend, d0, DiskData.resetRight, DiskData.resetLeft, DiskData.cost,
      Tile.bill, Tile.cell, DiskData.build, toll, pole, dist_self]
    congr 1; congr 1; funext k; ring
  let dr : DiskRec := (DiskRec.ofDiskData d0).shift (-a.d.leftX)
  have hsrc_dr : dr.src = pole 0 := by
    funext k
    simp only [dr, DiskRec.shift_src, DiskRec.ofDiskData_src, pole, xy0, xy1, add_neg_cancel]
  have hdst_dr : dr.dst = pole (a.d.rightX - a.d.leftX) := by
    funext k
    simp only [dr, DiskRec.shift_dst, DiskRec.ofDiskData_dst, pole, xy0, xy1, sub_eq_add_neg]
  have hstep_dr : dr.step = d0.cost := by
    simp [dr, DiskRec.shift_step, DiskRec.ofDiskData_step_eq]
  have hreal : StrictOrSingleRealizes (extend [a.bill] a.cell.a a.cell.c)
      (a.dst.pt j 0 - a.src.pt i 0) := by
    rw [hD, hcost, ← hstep_dr]
    refine ⟨by linarith, .inr ⟨dr.src, dr.dst, dr.toDiskData, rfl, hsrc_dr, hdst_dr⟩⟩
  exact ⟨pad_start_of_mark_eq_L hsrcL, pad_end_of_mark_eq_R hdstR, hreal⟩

/-- 任意长度 `< N` 的 `Tape true` 段落都可以拼为 `Pieces (AsChain StrictOrSingleRealizes)` 路线 -/
theorem tape_true_pieces_strictOrSingle {N : ℕ} {ys : List Tile} {p q : Port} {i j : Bool}
    (t : Tape true ys p q) (weak : Weak ys) (back : ∀ w ∈ ys, Back w)
    (hp : Mark p i) (hq : Mark q j) (hlen : ys.length < N) :
    ∃ k₁ k₂, p.pt k₁ = p.pt i ∧ q.pt k₂ = q.pt j ∧
      Pieces (AsChain StrictOrSingleRealizes) N p.g (ys.map Tile.bill) k₁ k₂ (q.pt j 0 - p.pt i 0) := by
  have hle : p.pt i 0 ≤ q.pt j 0 := tape_true_mark_le t hp hq
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq, sub_self]
    exact tape_coincident_pieces (L := AsChain StrictOrSingleRealizes) (N := N)
      (by exact match t with | .single d => .single d | .cons d _ tl => .cons d (by simp) (by
        have aux : ∀ {xs : List Tile} {u v : Port}, Tape true xs u v → Tape false xs u v := by
          intro xs u v hx; induction hx with
          | single z => exact .single z
          | cons z _ _ ih => exact .cons z (by simp) ih
        exact aux tl)) hp hq heq
  · rcases erase_zero_with_erase t back with ⟨hpq, _⟩ | ⟨zs, her1, sub, tzs, red⟩
    · subst hpq
      have hX := le_antisymm (hp.2 j hq.1) (hq.2 i hp.1)
      linarith
    · have hweak_z : Weak zs := List.Pairwise.sublist sub weak
      obtain ⟨ws, her2, len2, tws, strong, _, red2⟩ := compress_tape_with_erase tzs hweak_z red
      have her : Erase (ys.map Tile.bill) (ws.map Tile.bill) := .trans her1 her2
      have hws_lt : (ws.map Tile.bill).length < N := by
        simp only [List.length_map]
        exact lt_of_le_of_lt (len2.trans sub.length_le) hlen
      have hnn : ∀ s ∈ ws.map Tile.bill, 0 ≤ s.gate := by
        intro s hs; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hs; exact dist_nonneg
      have hne : ws.map Tile.bill ≠ [] := fun he => tws.ne (List.map_eq_nil_iff.mp he)
      have hex_eq : exitGate (ys.map Tile.bill) p.g = q.g := exitGate_eq_of_tape t
      refine ⟨i, j, rfl, rfl, ?_⟩
      cases tws with
      | single a =>
        obtain ⟨pa, pc, hreal⟩ := single_tile_pad_and_realize hp hq hlt
        exact Pieces.block her pa (by rw [hex_eq]; exact pc) hws_lt ⟨hne, hnn, hreal⟩
      | @cons a m rest op tail =>
        have htwo : 2 ≤ (a :: rest).length := by
          have := List.length_pos_iff.mpr tail.ne; simp; omega
        obtain ⟨a', b', mid, heq_list, hp_eq, hq_eq, hL, hR⟩ :=
          ends_of_tape (.cons a op tail) htwo hp hq
        have hclean : Clean (a' :: (mid ++ [b'])) := by
          rw [← heq_list]
          exact ⟨strong, red2, fun w hw => Tile.rise (red2 w hw)⟩
        have t' : Tape true (a' :: (mid ++ [b'])) a'.src b'.dst := by
          rw [← heq_list, ← hp_eq, ← hq_eq]; exact .cons a op tail
        have hsr : StrictRun a'.d.leftX (restore a' b' mid) b'.d.rightX :=
          strict_restored t' hclean
        have hD : b'.d.rightX - a'.d.leftX = q.pt j 0 - a.src.pt i 0 := by
          rw [hL, hR]; rfl
        have hL' : a'.src.pt i = a'.cell.L := by
          rw [← congrArg Port.pt hp_eq]; exact hL
        have hR' : b'.dst.pt j = b'.cell.R := by
          rw [← congrArg Port.pt hq_eq]; exact hR
        have pa : Pad i a.src.g a'.cell.a := by
          rw [hp_eq]; exact pad_start_of_mark_eq_L hL'
        have pc : Pad j q.g b'.cell.c := by
          rw [hq_eq]; exact pad_end_of_mark_eq_R hR'
        have hreal : StrictOrSingleRealizes
            (extend ((a :: rest).map Tile.bill) a'.cell.a b'.cell.c) (q.pt j 0 - a.src.pt i 0) := by
          rw [heq_list]
          exact ⟨by linarith, .inl ⟨a'.d.leftX, b'.d.rightX, hD, hsr⟩⟩
        exact Pieces.block her pa (by rw [hex_eq]; exact pc) hws_lt ⟨hne, hnn, hreal⟩

/-- 任意长度 `< N` 的 `Tape false` 段落均可拼为 `Pieces (AsChain StrictOrSingleRealizes)` 路线 -/
theorem tape_false_pieces_strictOrSingle {N : ℕ} {ys : List Tile} {p q : Port} {i j : Bool}
    (t : Tape false ys p q) (weak : Weak ys) (back : ∀ w ∈ ys, Back w)
    (hp : Mark p i) (hq : Mark q j) (hlen : ys.length < N) :
    ∃ k₁ k₂, p.pt k₁ = p.pt i ∧ q.pt k₂ = q.pt j ∧
      Pieces (AsChain StrictOrSingleRealizes) N p.g (ys.map Tile.bill) k₁ k₂ (q.pt j 0 - p.pt i 0) := by
  induction ys using WellFounded.induction (measure (fun s : List Tile => s.length)).wf
    generalizing p q i j with
  | h ys ih =>
    rcases splitTape t with htrue | ⟨a, b, r, m, happ, ha, hb, hm⟩
    · exact tape_true_pieces_strictOrSingle htrue weak back hp hq hlen
    · have hA := List.length_pos_iff.mpr ha.ne
      have hB := List.length_pos_iff.mpr hb.ne
      have hltA : a.length < ys.length := by rw [happ, List.length_append]; omega
      have hltB : b.length < ys.length := by rw [happ, List.length_append]; omega
      have hweakA : Weak a := by
        rw [happ] at weak; exact (List.pairwise_append.mp weak).1
      have hweakB : Weak b := by
        rw [happ] at weak; exact (List.pairwise_append.mp weak).2.1
      have hbackA : ∀ w ∈ a, Back w := fun w hw => back w (by rw [happ]; exact List.mem_append_left _ hw)
      have hbackB : ∀ w ∈ b, Back w := fun w hw => back w (by rw [happ]; exact List.mem_append_right _ hw)
      obtain ⟨k₁, k₂, hk₁, hk₂, hpa⟩ := ih a hltA ha hweakA hbackA hp hm (lt_trans hltA hlen)
      obtain ⟨k₃, k₄, hk₃, hk₄, hpb⟩ := ih b hltB hb hweakB hbackB hm hq (lt_trans hltB hlen)
      have hexA : exitGate (a.map Tile.bill) p.g = r.g := exitGate_eq_of_tape ha
      have hsum : (r.pt m 0 - p.pt i 0) + (q.pt j 0 - r.pt m 0) = q.pt j 0 - p.pt i 0 := by ring
      refine ⟨k₁, k₄, hk₁, hk₄, ?_⟩
      rw [happ, List.map_append, ← hsum]
      by_cases hmatch : k₂ = k₃
      · subst hmatch
        exact Pieces.glue hpa (hexA.symm ▸ hpb)
      · have hflip : k₃ = !k₂ := by cases k₂ <;> cases k₃ <;> simp_all
        have hr_eq : r.pt true = r.pt false := by
          have he := hk₂.trans hk₃.symm
          rw [hflip] at he
          cases k₂
          · exact he.symm
          · exact he
        have hrg0 : r.g = 0 := by unfold Port.g; rw [hr_eq, dist_self]
        have hpa' : Pieces (AsChain StrictOrSingleRealizes) N p.g (a.map Tile.bill) k₁ k₃
            (r.pt m 0 - p.pt i 0) := by
          rw [hflip]; exact flip_pieces_at_zero_exit hpa (hexA.trans hrg0)
        exact Pieces.glue hpa' (hexA.symm ▸ hpb)

/-- 主引理：任意长度 `< N`、弱中心有序的 `ChainRec ds (pole l) (pole r)` 都存在合法路线
    `Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i j (r - l)`；
    当 `l = r`（轴上重合终端）时直接走 `zero_length_chain_pieces` 不调用 `Pieces.block`。 -/
theorem chainRec_shorter_pieces_strictOrSingle {N : ℕ} {l r : ℝ} {ds : List DiskRec}
    (hc : ChainRec ds (pole l) (pole r))
    (hord : (ds.map DiskRec.x).Pairwise (· ≤ ·))
    (hlen : ds.length < N) (i j : Bool) :
    Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i j (r - l) := by
  by_cases hlr : l = r
  · subst hlr; simpa using zero_length_chain_pieces (L := AsChain StrictOrSingleRealizes) (N := N) hc i j
  · have zero : Gate (flat 0) (toll (pole l)) := by intro k; simp [flat, toll, pole]
    obtain ⟨ts, hz, chain, cost, rank, back⟩ := get_tape hc.toMeasured (flat 0) zero
    have hweak : Weak ts := List.pairwise_map.mp (rank.symm ▸ hord)
    have hts_lt : ts.length < N := by
      have : ts.length = ds.length := by
        have := congrArg List.length cost
        simpa using this
      omega
    let A := portOf (pole l) (flat 0) zero
    let B := portOf (pole r) (finish (ds.map DiskRec.step) (flat 0)) hz
    have mA : Mark A true := ⟨rfl, fun _ _ => le_rfl⟩
    have mB : Mark B true := ⟨rfl, fun _ _ => le_rfl⟩
    obtain ⟨k₁, k₂, _, _, hp⟩ := tape_false_pieces_strictOrSingle chain hweak back mA mB hts_lt
    have hgA : A.g = 0 := by simp [A, Port.g, portOf, pole]
    have hD : B.pt true 0 - A.pt true 0 = r - l := by simp [A, B, portOf, pole]
    rw [hgA, cost, hD] at hp
    have hp1 : Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i k₂ (r - l) := by
      by_cases h : i = k₁
      · rwa [h]
      · have : i = !k₁ := by cases i <;> cases k₁ <;> simp_all
        rw [this]; exact flip_pieces_at_zero_entry hp
    by_cases h2 : j = k₂
    · rwa [h2]
    · have : j = !k₂ := by cases j <;> cases k₂ <;> simp_all
      rw [this]; exact flip_pieces_at_zero_exit hp1 (exitGate_eq_zero_of_chain_pole hc 0)

/-! ## 四、零半径切分、价格可加性与 `Extremum.Boundary` 零半径分支消去 -/

theorem advance_zero_step (p : Pair) :
    advance ⟨flat 0, 0⟩ p = flat (min (p true) (p false)) := by
  funext i
  cases i <;> simp [advance, flat, min_comm]

theorem finish_append (xs ys : List Step) (p : Pair) :
    finish (xs ++ ys) p = finish ys (finish xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons s ss ih => exact ih (advance s p)

/-- 零半径步 `⟨flat 0, 0⟩` 将整链最短路费用精确拆为前后两段之和 -/
theorem price_split_at_zero_step (pre post : List Step) :
    price (pre ++ ⟨flat 0, 0⟩ :: post) = price pre + price post := by
  unfold price
  rw [finish_append]
  change min (finish post (advance ⟨flat 0, 0⟩ (finish pre (flat 0))) true)
      (finish post (advance ⟨flat 0, 0⟩ (finish pre (flat 0))) false) = _
  rw [advance_zero_step]
  let c := min (finish pre (flat 0) true) (finish pre (flat 0) false)
  have hshift (i : Bool) : finish post (flat c) i = finish post (flat 0) i + c := by
    have := shift post (flat 0) c i
    have hfe : (fun j : Bool => flat 0 j + c) = flat c := by funext j; simp [flat]
    rwa [hfe] at this
  rw [hshift true, hshift false]
  dsimp only [c]
  simp only [min_def]
  split_ifs <;> linarith

theorem zero_radius_chain_price_split {pre post : List DiskRec} {d : DiskRec} (hr0 : d.r = 0) :
    price ((pre ++ d :: post).map DiskRec.step) =
      price (pre.map DiskRec.step) + price (post.map DiskRec.step) := by
  have hst : d.step = ⟨flat 0, 0⟩ := (zero_radius_disk_collapse d hr0).2.2.2.2.1
  rw [List.map_append, List.map_cons, hst]
  exact price_split_at_zero_step _ _

/-- **核心升级定理**：含零半径盘、定长 `N` 的归一化 `ChainRec ds (pole 0) (pole 1)`
    （全面覆盖 `d.x = 0`、`d.x = 1`、`0 < d.x < 1` 及非空重合终端子链），
    无条件构造 `Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i j 1`！ -/
theorem zero_radius_pieces_strictOrSingle {N : ℕ} {ds : List DiskRec}
    (hlen : ds.length = N)
    (hc : ChainRec ds (pole 0) (pole 1))
    (hord : (ds.map DiskRec.x).Pairwise (· ≤ ·))
    (hz : ∃ d ∈ ds, d.r = 0) :
    ∃ i j, Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i j 1 := by
  obtain ⟨pre, post, d, hsplit, hr0, hpre, hpost⟩ := hc.split_at_zero hz
  have hstep_d : d.step = ⟨flat 0, 0⟩ := (zero_radius_disk_collapse d hr0).2.2.2.2.1
  have hpre_len : pre.length < N := by
    have : ds.length = pre.length + 1 + post.length := by simp [hsplit]; omega
    omega
  have hpost_len : post.length < N := by
    have : ds.length = pre.length + 1 + post.length := by simp [hsplit]; omega
    omega
  have hpre_ord : (pre.map DiskRec.x).Pairwise (· ≤ ·) := by
    rw [hsplit, List.map_append, List.map_cons] at hord
    exact (List.pairwise_append.mp hord).1
  have hpost_ord : (post.map DiskRec.x).Pairwise (· ≤ ·) := by
    rw [hsplit, List.map_append, List.map_cons] at hord
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).2
  have hmap : ds.map DiskRec.step =
      (pre.map DiskRec.step ++ [⟨flat 0, 0⟩]) ++ post.map DiskRec.step := by
    simp [hsplit, hstep_d]
  refine ⟨true, true, ?_⟩
  rw [hmap]
  rcases hpre with ⟨rfl, hp0⟩ | hpc
  · have hdx0 : d.x = 0 := by
      have := congrArg (fun s : Sites => s true 0) hp0; simp [pole] at this; linarith
    rcases hpost with ⟨rfl, hp1⟩ | hpostc
    · exfalso
      have := congrArg (fun s : Sites => s true 0) hp1; simp [pole, hdx0] at this
    · have hfree := zero_radius_step_free (AsChain StrictOrSingleRealizes) N 0
      have hp := chainRec_shorter_pieces_strictOrSingle hpostc hpost_ord hpost_len true true
      have := Pieces.glue hfree hp
      simpa [hdx0, exitGate] using this
  · rcases hpost with ⟨rfl, hp1⟩ | hpostc
    · have hdx1 : d.x = 1 := by
        have := congrArg (fun s : Sites => s true 0) hp1; simp [pole] at this; linarith
      have hp := chainRec_shorter_pieces_strictOrSingle hpc hpre_ord hpre_len true true
      have hfree : Pieces (AsChain StrictOrSingleRealizes) N (exitGate (pre.map DiskRec.step) 0)
          [⟨flat 0, 0⟩] true true 0 := zero_radius_step_free _ _ _
      have := Pieces.glue hp hfree
      simpa [hdx1] using this
    · have hp1 := chainRec_shorter_pieces_strictOrSingle hpc hpre_ord hpre_len true true
      have hfree : Pieces (AsChain StrictOrSingleRealizes) N (exitGate (pre.map DiskRec.step) 0)
          [⟨flat 0, 0⟩] true true 0 := zero_radius_step_free _ _ _
      have hleft := Pieces.glue hp1 hfree
      have hlast_all : ∀ s : Step,
          (pre.map DiskRec.step ++ [(⟨flat 0, 0⟩ : Step)]).getLast? = some s → s.gate = 0 := by
        intro s hs; simp at hs; subst hs; rfl
      have hg_zero : exitGate (pre.map DiskRec.step ++ [(⟨flat 0, 0⟩ : Step)]) 0 = 0 :=
        exitGate_eq_zero_of_last_zero _ 0 (by simp) hlast_all
      have hp2 := chainRec_shorter_pieces_strictOrSingle hpostc hpost_ord hpost_len true true
      rw [← hg_zero] at hp2
      have hall := Pieces.glue hleft hp2
      have hsum : (d.x - 0 + 0) + (1 - d.x) = 1 := by ring
      rwa [hsum] at hall

/-- 零半径超标子链分离引理：
    超标链含零半径盘 `d` 时，必有一侧非空更短子链严格超标；
    若 `d.x = l`（左重合终端），必为右侧 `post` 超标；
    若 `d.x = r`（右重合终端），必为左侧 `pre` 超标。 -/
theorem zero_radius_chain_strict_subviolation {ds : List DiskRec} {l r U : ℝ}
    (hc : ChainRec ds (pole l) (pole r))
    (hord : (ds.map DiskRec.x).Pairwise (· ≤ ·))
    (hbad : U * (r - l) < price (ds.map DiskRec.step))
    (hz : ∃ d ∈ ds, d.r = 0) :
    ∃ (sub : List DiskRec) (l' r' : ℝ),
      sub.length < ds.length ∧
      ChainRec sub (pole l') (pole r') ∧
      (sub.map DiskRec.x).Pairwise (· ≤ ·) ∧
      l' ≤ r' ∧
      U * (r' - l') < price (sub.map DiskRec.step) := by
  obtain ⟨pre, post, d, hsplit, hr0, hpre, hpost⟩ := hc.split_at_zero hz
  have hpsplit : price (ds.map DiskRec.step) =
      price (pre.map DiskRec.step) + price (post.map DiskRec.step) := by
    rw [hsplit]; exact zero_radius_chain_price_split hr0
  have hpre_len : pre.length < ds.length := by
    have : ds.length = pre.length + 1 + post.length := by simp [hsplit]; omega
    omega
  have hpost_len : post.length < ds.length := by
    have : ds.length = pre.length + 1 + post.length := by simp [hsplit]; omega
    omega
  have hpre_ord : (pre.map DiskRec.x).Pairwise (· ≤ ·) := by
    rw [hsplit, List.map_append, List.map_cons] at hord
    exact (List.pairwise_append.mp hord).1
  have hpost_ord : (post.map DiskRec.x).Pairwise (· ≤ ·) := by
    rw [hsplit, List.map_append, List.map_cons] at hord
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).2
  have hadd : U * (r - l) = U * (d.x - l) + U * (r - d.x) := by ring
  by_cases hL : U * (d.x - l) < price (pre.map DiskRec.step)
  · rcases hpre with ⟨rfl, hp0⟩ | hpc
    · exfalso
      have hx : l = d.x := by
        have := congrArg (fun s : Sites => s true 0) hp0; simp [pole] at this; linarith
      simp [hx, price, finish, flat] at hL
    · exact ⟨pre, l, d.x, hpre_len, hpc, hpre_ord, chainRec_pole_le hpc, hL⟩
  · have hR : U * (r - d.x) < price (post.map DiskRec.step) := by linarith
    rcases hpost with ⟨rfl, hp1⟩ | hpostc
    · exfalso
      have hx : d.x = r := by
        have := congrArg (fun s : Sites => s true 0) hp1; simp [pole] at this; linarith
      simp [hx, price, finish, flat] at hR
    · exact ⟨post, d.x, r, hpost_len, hpostc, hpost_ord, chainRec_pole_le hpostc, hR⟩

/-- 端到端升级定理（接 `Lean15E.normalized_strictRun_limit_and_zero_radius`）：
    不仅给出 `Pieces (AsChain MeasuredRealizes)`，更升级为纯几何的
    `Pieces (AsChain StrictOrSingleRealizes)`，从而直接对接仅假设 `StrictRun` 归纳的 `Padding.attained_walk`！ -/
theorem normalized_strictRun_limit_zero_radius_strictOrSingle {N : ℕ} {B : ℝ} {ss : ℕ → List Step}
    (hrun : ∀ n, StrictRun 0 (ss n) 1)
    (hlen : ∀ n, (ss n).length = N)
    (hB : 0 ≤ B)
    (hbound : ∀ n, ∃ ds : List DiskRec,
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = ss n ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, d.r ≤ B)) :
    ∃ (ds : List DiskRec) (j : ℕ → ℕ),
      ds.length = N ∧ StrictMono j ∧
      ChainRec ds (pole 0) (pole 1) ∧
      Measured (ds.map DiskRec.step) (ds.map DiskRec.x) (pole 0) (pole 1) ∧
      (ds.map DiskRec.x).Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, 0 ≤ d.x ∧ d.x ≤ 1) ∧
      (∀ d ∈ ds, d.r ≤ B) ∧
      Tracks (ss ∘ j) (ds.map DiskRec.step) ∧
      Tendsto (fun n => price (ss (j n))) atTop (𝓝 (price (ds.map DiskRec.step))) ∧
      ((∃ d ∈ ds, d.r = 0) →
        (∃ i j', Pieces (AsChain StrictOrSingleRealizes) N 0 (ds.map DiskRec.step) i j' 1) ∧
        (∀ U : ℝ, π / 2 ≤ U → U < price (ds.map DiskRec.step) →
          ∃ L R ys, StrictRun L ys R ∧ ys.length < N ∧ U * (R - L) < price ys)) := by
  obtain ⟨ds, j, hlen₀, hj, hc₀, hm₀, hord₀, hint₀, hrad₀, htr, hpr, hz_branch⟩ :=
    normalized_strictRun_limit_and_zero_radius hrun hlen hB hbound
  refine ⟨ds, j, hlen₀, hj, hc₀, hm₀, hord₀, hint₀, hrad₀, htr, hpr, ?_⟩
  intro hz
  exact ⟨zero_radius_pieces_strictOrSingle hlen₀ hc₀ hord₀ hz, (hz_branch hz).2⟩

/-- 归一化定长有界半径 `StrictRun` 族 -/
def BoundedStrictFamily (N : ℕ) (B : ℝ) : Set (List Step) :=
  {ss | ss.length = N ∧ StrictRun 0 ss 1 ∧
    ∃ ds : List DiskRec,
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = ss ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, d.r ≤ B)}

/-- 仅剩的全正半径边界条件（零半径分支已由 `boundary_zero_radius_discharged` 无条件消去） -/
def NonZeroRadiusBoundary (N : ℕ) (B : ℝ) : Prop :=
  ∀ (seq : ℕ → List Step) (xs : List Step) (ds : List DiskRec),
    (∀ n, seq n ∈ BoundedStrictFamily N B) →
    Tracks seq xs →
    ds.length = N →
    ChainRec ds (pole 0) (pole 1) →
    ds.map DiskRec.step = xs →
    (ds.map DiskRec.x).Pairwise (· ≤ ·) →
    (∀ d ∈ ds, 0 ≤ d.x ∧ d.x ≤ 1) →
    (∀ d ∈ ds, d.r ≤ B) →
    (∀ d ∈ ds, 0 < d.r) →
    xs ∈ BoundedStrictFamily N B ∨
      ∃ i j, Pieces (AsChain StrictOrSingleRealizes) N 0 xs i j 1

/-- 将 `NonZeroRadiusBoundary` 与零半径分支消去合成完整的 `Extremum.Boundary` -/
theorem boundary_zero_radius_discharged {N : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hpos : NonZeroRadiusBoundary N B) :
    Boundary (BoundedStrictFamily N B) (AsChain StrictOrSingleRealizes) N := by
  intro seq xs hmem htr
  have hrun : ∀ n, StrictRun 0 (seq n) 1 := fun n => (hmem n).2.1
  have hlen : ∀ n, (seq n).length = N := fun n => (hmem n).1
  have hbd : ∀ n, ∃ ds : List DiskRec,
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = seq n ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, d.r ≤ B) := fun n => (hmem n).2.2
  obtain ⟨ds, j, hlen₀, hj, hc₀, _, hord₀, hint₀, hrad₀, htr_j, _, hz_branch⟩ :=
    normalized_strictRun_limit_zero_radius_strictOrSingle hrun hlen hB hbd
  have hxs : ds.map DiskRec.step = xs := (tracks_limit_eq_of_subseq hj htr htr_j).symm
  by_cases hz : ∃ d ∈ ds, d.r = 0
  · right
    rw [← hxs]
    exact (hz_branch hz).1
  · push Not at hz
    have hpos_r : ∀ d ∈ ds, 0 < d.r := fun d hd => lt_of_le_of_ne d.hr (hz d hd).symm
    exact hpos seq xs ds hmem htr hlen₀ hc₀ hxs hord₀ hint₀ hrad₀ hpos_r

/-- 条件极大化定理：
    在 `π / 2 ≤ U`、`StrictRun` 长度 `< N` 归纳假设、统一半径界 `B`、
    盒界 `S` 以及仅针对全正半径极限的 `NonZeroRadiusBoundary` 下，
    **零半径分支完全无需额外假设**，直接接入 `Extremum.extremum` / `Padding.attained_walk`！ -/
theorem extremum_zero_radius_branch_eliminated {N : ℕ} {U B S : ℝ}
    (hu : π / 2 ≤ U)
    (hB : 0 ≤ B)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L))
    (box : ∀ xs ∈ BoundedStrictFamily N B, ∀ s ∈ xs, Boxed S s)
    (hpos : NonZeroRadiusBoundary N B)
    (bad : ∃ xs ∈ BoundedStrictFamily N B, U < price xs) :
    ∃ xs ∈ BoundedStrictFamily N B, U < price xs ∧
      ∀ ys ∈ BoundedStrictFamily N B, price ys ≤ price xs := by
  have hu1 : 1 ≤ U := by linarith [Real.two_le_pi]
  have sm : SmallerBound (AsChain StrictOrSingleRealizes) N U :=
    smallerBound_of_strictRun_ih hu ih
  exact extremum hu1 sm (fun _ h => h.1) box (boundary_zero_radius_discharged hB hpos) bad

#print axioms exitGate_eq_of_tape
#print axioms tape_true_single_of_same_mark_x
#print axioms single_tile_coincident_pieces
#print axioms tape_coincident_pieces
#print axioms zero_length_chain_pieces
#print axioms zero_length_chain_price_zero
#print axioms counterexample_coincident_no_single_sameRail
#print axioms single_disk_price_le
#print axioms smallerBound_of_strictRun_ih
#print axioms single_nondegenerate_not_strictRun
#print axioms erase_zero_with_erase
#print axioms combine_with_cost
#print axioms compress_tape_with_erase
#print axioms single_tile_pad_and_realize
#print axioms tape_true_pieces_strictOrSingle
#print axioms tape_false_pieces_strictOrSingle
#print axioms chainRec_shorter_pieces_strictOrSingle
#print axioms price_split_at_zero_step
#print axioms zero_radius_chain_price_split
#print axioms zero_radius_pieces_strictOrSingle
#print axioms zero_radius_chain_strict_subviolation
#print axioms normalized_strictRun_limit_zero_radius_strictOrSingle
#print axioms boundary_zero_radius_discharged
#print axioms extremum_zero_radius_branch_eliminated

end
end DT.Lean16C

