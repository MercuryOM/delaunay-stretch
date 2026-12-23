import TurnBase
import Lean15A

open Real DT.Ladder DT.Ladder.Lean15A DT.Turn

namespace DT.Lean18B
noncomputable section

/-! # Lean18B：切链（`split_unit` 与 `atX (pole 1)` 退化缺口的严格判定）

对照 `outputs/Lean18/Round18.md` B 组目标：
> B 切链。证明
> `split_unit {xs ys : List Step} {s : Step} (h : StrictRun 0 (xs ++ s :: ys) 1) :`
> `∃ p q, ∃ d : DiskData p q, s = d.cost ∧ Good d ∧ Ends p ∧ Ends q ∧`
> `(xs ≠ [] → SplitGate p) ∧ (ys ≠ [] → SplitGate q) ∧`
> `Slice 0 d.x (pole 0) xs p ∧ Slice d.x 1 q ys (pole 1) ∧ atX p < atX q`。

**重要发现（形式化审计）**：
`DT.Ladder.atX p` 定义为 `(p true 1 * p false 0 - p false 1 * p true 0) / (p true 1 - p false 1)`。
在虚拟极点 `pole x` 上，`p true 1 = p false 1 = 0`，因此 Lean 中除法 `0 / 0 = 0`，即 `atX (pole x) = 0`。
当 `ys = []`（末盘）时，`Slice d.x 1 q [] (pole 1)` 强制 `q = pole 1`，于是 `atX q = 0`；
同时每条 `StrictRun` 长度 ≥ 2，故 `xs ≠ []`，`SplitGate p` 且 `Slice 0 d.x (pole 0) xs p` 强制 `0 < atX p`。
因此原字面结论 `atX p < atX q` 在**每一条** `StrictRun 0 (xs ++ [s]) 1` 上都为假！
本文件同时给出：
1. `gateX`（在 `SplitGate` 上等于 `atX`，在 `pole x` 上等于 `x`）下的完整正确定理 `split_unit`
   及三类分支推论 `split_unit_first`、`split_unit_internal`、`split_unit_last`；
2. 对原字面命题（末尾写 `atX p < atX q`）的严格证伪 `split_unit_last_impossible`、
   具体二盘见证 `exists_strictRun_unit_two` 与总否定定理 `split_unit_literal_false`。
-/

/-- 修正后的门轴截位置：对实体门（`p true 1 ≠ p false 1`）等于 `atX p`，
    对虚拟极点 `pole x` 等于 `x`（避免 Lean 中 `0 / 0 = 0` 的退化）。 -/
def gateX (p : Sites) : ℝ :=
  if p true 1 = p false 1 then p true 0 else atX p

@[simp]
theorem gateX_pole (x : ℝ) : gateX (pole x) = x := by
  simp [gateX, pole]

theorem gateX_of_splitGate {p : Sites} (hp : SplitGate p) : gateX p = atX p := by
  have hne : p true 1 ≠ p false 1 := by
    intro h
    linarith [hp.1, hp.2]
  simp [gateX, hne]

@[simp]
theorem atX_pole (x : ℝ) : atX (pole x) = 0 := by
  simp [atX, pole]

/-! ## `StrictTail` / `StrictRun` 转 `Slice` 与切链 -/

theorem strictTail_ne_nil {x R : ℝ} {p : Sites} {ss : List Step}
    (h : StrictTail x p ss R) : ss ≠ [] := by
  cases h <;> simp

theorem strictRun_length_ge_two {L R : ℝ} {ss : List Step}
    (h : StrictRun L ss R) : 2 ≤ ss.length := by
  obtain ⟨bs, hbs⟩ := strictRunSync_of_strictRun h
  have := hbs.two_le
  rwa [hbs.length_eq] at this

theorem strictTail_x_lt_R {x R : ℝ} {p : Sites} {ss : List Step}
    (hp : SplitGate p) (ht : StrictTail x p ss R) : x < R := by
  induction ht with
  | last d hxd _ =>
    obtain ⟨hr, ha, hapi⟩ := split_start_bounds d hp
    exact hxd.trans (x_lt_rightX_of_pos d hr ha hapi)
  | next d hxd hq _ _ ih =>
    exact hxd.trans (ih hq)

theorem strictTail_cons_inv {l R : ℝ} {p : Sites} {x0 : Step} {zs : List Step}
    (h : StrictTail l p (x0 :: zs) R) :
    (zs = [] ∧ ∃ q, ∃ d : DiskData p q,
      x0 = d.resetRight.cost ∧ R = d.rightX ∧ l < d.x ∧ atX p < d.rightX) ∨
    (∃ q, ∃ d : DiskData p q,
      x0 = d.cost ∧ l < d.x ∧ SplitGate q ∧ atX p < atX q ∧ StrictTail d.x q zs R) := by
  cases h with
  | last d hld hpd => exact Or.inl ⟨rfl, _, d, rfl, rfl, hld, hpd⟩
  | next d hld hq hpq ht => exact Or.inr ⟨_, d, rfl, hld, hq, hpq, ht⟩

theorem slice_of_strictTail {x R : ℝ} {p : Sites} {ss : List Step}
    (hp : SplitGate p) (h : StrictTail x p ss R) :
    Slice x R p ss (pole R) := by
  induction h with
  | last d hxd _ =>
    obtain ⟨hr, ha, hapi⟩ := split_start_bounds d hp
    have hrx : d.x < d.rightX := x_lt_rightX_of_pos d hr ha hapi
    exact Slice.cons d.resetRight ⟨hr, ha, hapi⟩ hxd
      (fun hne => (hne rfl).elim) (Slice.nil hrx)
  | next d hxd hq _ _ ih =>
    obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
    exact Slice.cons d ⟨hr, ha, hapi⟩ hxd (fun _ => hq) (ih hq)

theorem split_tail {l R : ℝ} {p : Sites} {xs ys : List Step} {s : Step}
    (hp : SplitGate p) (h : StrictTail l p (xs ++ s :: ys) R) :
    ∃ a b, ∃ d : DiskData a b,
      s = d.cost ∧
      Good d ∧
      SplitGate a ∧
      (ys = [] → b = pole R ∧ d.rightX = R) ∧
      (ys ≠ [] → SplitGate b) ∧
      Slice l d.x p xs a ∧
      Slice d.x R b ys (pole R) ∧
      (ys = [] → atX a < R) ∧
      (ys ≠ [] → atX a < atX b) ∧
      d.x < R := by
  induction xs generalizing l p with
  | nil =>
    simp only [List.nil_append] at h
    rcases strictTail_cons_inv h with ⟨hys, _, d, hs, hR, hld, hpd⟩ | ⟨q, d, hs, hld, hq, hpq, htail⟩
    · subst hys; subst hR
      obtain ⟨hr, ha, hapi⟩ := split_start_bounds d hp
      have hrx : d.x < d.rightX := x_lt_rightX_of_pos d hr ha hapi
      exact ⟨p, pole d.rightX, d.resetRight, hs, ⟨hr, ha, hapi⟩, hp,
        fun _ => ⟨rfl, rfl⟩,
        fun hne => (hne rfl).elim,
        Slice.nil hld,
        Slice.nil hrx,
        fun _ => hpd,
        fun hne => (hne rfl).elim,
        hrx⟩
    · subst hs
      obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
      have hys_ne : ys ≠ [] := strictTail_ne_nil htail
      exact ⟨p, q, d, rfl, ⟨hr, ha, hapi⟩, hp,
        fun h0 => (hys_ne h0).elim,
        fun _ => hq,
        Slice.nil hld,
        slice_of_strictTail hq htail,
        fun h0 => (hys_ne h0).elim,
        fun _ => hpq,
        strictTail_x_lt_R hq htail⟩
  | cons x0 xs' ih =>
    simp only [List.cons_append] at h
    rcases strictTail_cons_inv h with ⟨hbad, _⟩ | ⟨q, d, hs, hld, hq, _, htail⟩
    · simp at hbad
    · subst hs
      obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
      obtain ⟨a, b, d', hs', hd', hSa, hys0, hysn, hS1, hS2, hat0, hatn, hdxR⟩ := ih hq htail
      exact ⟨a, b, d', hs', hd', hSa, hys0, hysn,
        Slice.cons d ⟨hr, ha, hapi⟩ hld (fun _ => hq) hS1,
        hS2, hat0, hatn, hdxR⟩

theorem split_run {L R : ℝ} {xs ys : List Step} {s : Step}
    (h : StrictRun L (xs ++ s :: ys) R) :
    ∃ p q, ∃ d : DiskData p q,
      s = d.cost ∧
      Good d ∧
      Ends p ∧
      Ends q ∧
      (xs = [] → p = pole L ∧ d.leftX = L) ∧
      (ys = [] → q = pole R ∧ d.rightX = R) ∧
      (xs ≠ [] → SplitGate p) ∧
      (ys ≠ [] → SplitGate q) ∧
      Slice L d.x (pole L) xs p ∧
      Slice d.x R q ys (pole R) ∧
      gateX p < gateX q ∧
      d.leftX < gateX q ∧
      gateX p < d.rightX ∧
      (xs = [] → L < atX q) ∧
      (ys = [] → atX p < R) ∧
      (xs ≠ [] → ys ≠ [] → atX p < atX q) ∧
      L < d.x ∧ d.x < R := by
  generalize hzs : xs ++ s :: ys = zs at h
  cases h with
  | @first _ _ q _ d hq hlx htail =>
    obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
    have hlx_lt : d.leftX < d.x := leftX_lt_x_of_pos d hr ha hapi
    have hq_in : d.leftX < atX q ∧ atX q < d.rightX :=
      inside_circle d.x d.r d.a d.hr d.ha d.bound hq d.center_stop
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hzs
      obtain ⟨hs_eq, hys_eq⟩ := hzs
      subst hs_eq
      subst hys_eq
      have hys_ne : ys ≠ [] := strictTail_ne_nil htail
      have hdxR : d.x < R := strictTail_x_lt_R hq htail
      have hrx_lt : d.x < d.rightX := x_lt_rightX_of_pos d hr ha hapi
      refine ⟨pole d.leftX, q, d.resetLeft, rfl, ⟨hr, ha, hapi⟩,
        Or.inr ⟨d.leftX, rfl⟩, Or.inl hq,
        fun _ => ⟨rfl, rfl⟩,
        fun h0 => (hys_ne h0).elim,
        fun hne => (hne rfl).elim,
        fun _ => hq,
        Slice.nil hlx_lt,
        slice_of_strictTail hq htail,
        ?_, ?_, ?_,
        fun _ => hlx,
        fun h0 => (hys_ne h0).elim,
        fun hne _ => (hne rfl).elim,
        hlx_lt, hdxR⟩
      · rw [gateX_pole, gateX_of_splitGate hq]; exact hlx
      · rw [gateX_of_splitGate hq]; exact hq_in.1
      · rw [gateX_pole]; exact hlx_lt.trans hrx_lt
    | cons x0 xs' =>
      simp only [List.cons_append, List.cons.injEq] at hzs
      obtain ⟨hx0, hrest⟩ := hzs
      subst hx0
      rw [← hrest] at htail
      obtain ⟨p, q', d', hs, hd', hSp, hys0, hysn, hS1, hS2, hat0, hatn, hdxR⟩ :=
        split_tail hq htail
      have hS1' : Slice d.leftX d'.x (pole d.leftX) (d.resetLeft.cost :: xs') p :=
        Slice.cons d.resetLeft ⟨hr, ha, hapi⟩ hlx_lt (fun _ => hq) hS1
      have hL_lt_dx : d.leftX < d'.x := by
        have aux : ∀ {l r : ℝ} {a b : Sites} {zs : List Step}, Slice l r a zs b → l < r := by
          intro l r a b zs hS
          induction hS with
          | nil lt => exact lt
          | cons _ _ lt _ _ ih => exact lt.trans ih
        exact aux hS1'
      have hgate_lt : gateX p < gateX q' := by
        by_cases hy : ys = []
        · obtain ⟨hq_eq, _⟩ := hys0 hy
          rw [hq_eq, gateX_pole, gateX_of_splitGate hSp]
          exact hat0 hy
        · rw [gateX_of_splitGate hSp, gateX_of_splitGate (hysn hy)]
          exact hatn hy
      have hleft_lt : d'.leftX < gateX q' := by
        have hpin : d'.leftX < atX p :=
          (inside_circle d'.x d'.r d'.a d'.hr d'.ha d'.bound hSp d'.center_start).1
        rw [← gateX_of_splitGate hSp] at hpin
        exact hpin.trans hgate_lt
      have hright_lt : gateX p < d'.rightX := by
        by_cases hy : ys = []
        · obtain ⟨_, hrx_eq⟩ := hys0 hy
          rw [gateX_of_splitGate hSp, hrx_eq]
          exact hat0 hy
        · have hqin : atX q' < d'.rightX :=
            (inside_circle d'.x d'.r d'.a d'.hr d'.ha d'.bound (hysn hy) d'.center_stop).2
          rw [← gateX_of_splitGate (hysn hy)] at hqin
          exact hgate_lt.trans hqin
      exact ⟨p, q', d', hs, hd', Or.inl hSp,
        (by
          by_cases hy : ys = []
          · exact Or.inr ⟨R, (hys0 hy).1⟩
          · exact Or.inl (hysn hy)),
        fun hne => by simp at hne,
        hys0,
        fun _ => hSp,
        hysn,
        hS1', hS2, hgate_lt, hleft_lt, hright_lt,
        fun hne => by simp at hne,
        hat0,
        fun _ hy => hatn hy,
        hL_lt_dx, hdxR⟩

/-! ## 主定理：`split_unit` 与三类推论 -/

/-- 修正后的 `split_unit`：用 `gateX` 统一表示实体门轴截与虚拟极点横坐标，
    同时显式给出首盘、内盘、末盘三种情形下的 `atX` 不等式与复位边界。 -/
theorem split_unit {xs ys : List Step} {s : Step} (h : StrictRun 0 (xs ++ s :: ys) 1) :
    ∃ p q, ∃ d : DiskData p q,
      s = d.cost ∧
      Good d ∧
      Ends p ∧
      Ends q ∧
      (xs = [] → p = pole 0 ∧ d.leftX = 0) ∧
      (ys = [] → q = pole 1 ∧ d.rightX = 1) ∧
      (xs ≠ [] → SplitGate p) ∧
      (ys ≠ [] → SplitGate q) ∧
      Slice 0 d.x (pole 0) xs p ∧
      Slice d.x 1 q ys (pole 1) ∧
      gateX p < gateX q ∧
      d.leftX < gateX q ∧
      gateX p < d.rightX ∧
      (xs = [] → 0 < atX q) ∧
      (ys = [] → atX p < 1) ∧
      (xs ≠ [] → ys ≠ [] → atX p < atX q) ∧
      0 < d.x ∧ d.x < 1 :=
  split_run h

/-- 内盘情形（`xs ≠ []` 且 `ys ≠ []`）：原字面 `atX p < atX q` 严格成立。 -/
theorem split_unit_internal {xs ys : List Step} {s : Step}
    (h : StrictRun 0 (xs ++ s :: ys) 1) (hx : xs ≠ []) (hy : ys ≠ []) :
    ∃ p q, ∃ d : DiskData p q,
      s = d.cost ∧ Good d ∧ Ends p ∧ Ends q ∧
      SplitGate p ∧ SplitGate q ∧
      Slice 0 d.x (pole 0) xs p ∧ Slice d.x 1 q ys (pole 1) ∧
      atX p < atX q := by
  obtain ⟨p, q, d, hs, hd, hep, heq, _, _, hSp, hSq, hS1, hS2, _, _, _, _, _, hlt, _, _⟩ :=
    split_unit h
  exact ⟨p, q, d, hs, hd, hep, heq, hSp hx, hSq hy, hS1, hS2, hlt hx hy⟩

/-- 首盘情形（`xs = []`）：`p = pole 0`, `d.leftX = 0`, `SplitGate q`, `0 < atX q`
    （因 `atX (pole 0) = 0`，此处字面 `atX p < atX q` 也巧合成立）。 -/
theorem split_unit_first {ys : List Step} {s : Step}
    (h : StrictRun 0 (s :: ys) 1) :
    ∃ q, ∃ d : DiskData (pole 0) q,
      s = d.cost ∧ Good d ∧ SplitGate q ∧ d.leftX = 0 ∧
      ys ≠ [] ∧ Slice d.x 1 q ys (pole 1) ∧
      0 < atX q ∧ atX (pole 0) < atX q ∧ 0 < d.x ∧ d.x < 1 := by
  have hys : ys ≠ [] := by
    have hlen := strictRun_length_ge_two h
    intro hy; subst hy; simp at hlen
  obtain ⟨p, q, d, hs, hd, _, _, hx0, _, _, hSq, _, hS2, _, _, _, hlt0, _, _, h0x, hx1⟩ :=
    split_unit (xs := []) h
  obtain ⟨hp, hlx⟩ := hx0 rfl
  subst hp
  exact ⟨q, d, hs, hd, hSq hys, hlx, hys, hS2, hlt0 rfl, by simpa using hlt0 rfl, h0x, hx1⟩

/-- 末盘情形（`ys = []`）：`q = pole 1`, `d.rightX = 1`, `SplitGate p`, `atX p < 1`。 -/
theorem split_unit_last {xs : List Step} {s : Step}
    (h : StrictRun 0 (xs ++ [s]) 1) :
    ∃ p, ∃ d : DiskData p (pole 1),
      s = d.cost ∧ Good d ∧ SplitGate p ∧ d.rightX = 1 ∧
      xs ≠ [] ∧ Slice 0 d.x (pole 0) xs p ∧
      atX p < 1 ∧ 0 < d.x ∧ d.x < 1 := by
  have hxs : xs ≠ [] := by
    have hlen := strictRun_length_ge_two h
    intro hx; subst hx; simp at hlen
  obtain ⟨p, q, d, hs, hd, _, _, _, hy0, hSp, _, hS1, _, _, _, _, _, hlt1, _, h0x, hx1⟩ :=
    split_unit (ys := []) h
  obtain ⟨hq, hrx⟩ := hy0 rfl
  subst hq
  exact ⟨p, d, hs, hd, hSp hxs, hrx, hxs, hS1, hlt1 rfl, h0x, hx1⟩

/-! ## 原字面 `atX p < atX q` 结论的严格证伪 -/

/-- 若 `d : DiskData (pole l) q` 满足 `Good d` 与 `l < d.x`，则 `pole l` 必为 `d` 的左轴截点 `d.leftX`。 -/
theorem disk_leftX_of_pole {l : ℝ} {q : Sites} (d : DiskData (pole l) q)
    (hg : Good d) (hlt : l < d.x) : d.leftX = l := by
  obtain ⟨hr, ha, hapi⟩ := hg
  have h0 : l = d.x + d.r * sin (d.u true) := by
    have := congrArg (fun p : P => p 0) (d.start true)
    simpa [pole, xyArc] using this
  have h1 : 0 = d.r * (cos (d.u true) - cos d.a) := by
    have := congrArg (fun p : P => p 1) (d.start true)
    simpa [pole, xyArc, radian] using this
  have hcos : cos (d.u true) = cos d.a := by
    have hdiff : cos (d.u true) - cos d.a = 0 := by
      exact (mul_eq_zero.mp h1.symm).resolve_left hr.ne'
    linarith
  have habs_le : |d.u true| ≤ d.a := by
    have hlo : -d.a ≤ d.u true := by simpa [radian] using d.lo true
    have hhi : d.u true ≤ d.a := by simpa [radian] using (d.order true).trans (d.hi true)
    exact abs_le.mpr ⟨hlo, hhi⟩
  have habs_eq : |d.u true| = d.a := by
    apply le_antisymm habs_le
    by_contra hlt_a
    push Not at hlt_a
    have hgt := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hapi.le hlt_a
    rw [cos_abs] at hgt
    linarith
  rcases abs_eq ha.le |>.mp habs_eq with hu | hu
  · rw [hu] at h0
    linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha hapi)]
  · rw [hu, sin_neg] at h0
    unfold DiskData.leftX
    linarith

/-- 从任意 `SplitGate` 门出发的非空 `Slice` 维持 `atX` 单调非降。 -/
theorem slice_split_atX_le {l r : ℝ} {p q : Sites} {xs : List Step}
    (hS : Slice l r p xs q) (hp : SplitGate p) (hq : SplitGate q) :
    atX p ≤ atX q := by
  induction hS with
  | nil _ => exact le_rfl
  | @cons _ _ p' m z ss' d _ _ endq rest ih =>
    cases ss' with
    | nil =>
      cases rest with
      | nil _ => exact (d.ordered_axis hp hq).1
    | cons _ _ =>
      have hm : SplitGate m := endq (by simp)
      exact (d.ordered_axis hp hm).1.trans (ih hm hq)

/-- 任一非空 `Slice 0 r (pole 0) xs p` 且 `SplitGate p` 必有 `0 < atX p`。 -/
theorem slice_atX_pos {r : ℝ} {xs : List Step} {p : Sites}
    (hS : Slice 0 r (pole 0) xs p) (hne : xs ≠ []) (hp : SplitGate p) :
    0 < atX p := by
  cases hS with
  | nil _ => exact (hne rfl).elim
  | @cons _ _ _ m _ ss' d hg hlt endq rest =>
    have hlx : d.leftX = 0 := disk_leftX_of_pole d hg hlt
    cases ss' with
    | nil =>
      cases rest with
      | nil _ =>
        have h := (inside_circle d.x d.r d.a d.hr d.ha d.bound hp d.center_stop).1
        unfold DiskData.leftX at hlx
        linarith
    | cons _ _ =>
      have hm : SplitGate m := endq (by simp)
      have h1 : 0 < atX m := by
        have h := (inside_circle d.x d.r d.a d.hr d.ha d.bound hm d.center_stop).1
        unfold DiskData.leftX at hlx
        linarith
      exact h1.trans_le (slice_split_atX_le rest hm hp)

/-- 对**任意** `StrictRun 0 (xs ++ [s]) 1`（`ys = []` 的末盘切分），
    原字面 `split_unit`（要求 `atX p < atX q`）均不可能成立。 -/
theorem split_unit_last_impossible {xs : List Step} {s : Step}
    (h : StrictRun 0 (xs ++ [s]) 1) :
    ¬ (∃ p q, ∃ d : DiskData p q,
      s = d.cost ∧ Good d ∧ Ends p ∧ Ends q ∧
      (xs ≠ [] → SplitGate p) ∧
      (([] : List Step) ≠ [] → SplitGate q) ∧
      Slice 0 d.x (pole 0) xs p ∧
      Slice d.x 1 q [] (pole 1) ∧
      atX p < atX q) := by
  have hxs : xs ≠ [] := by
    have hlen := strictRun_length_ge_two h
    intro hx; subst hx; simp at hlen
  rintro ⟨p, q, d, _, _, _, _, hSp, _, hS1, hS2, hlt⟩
  cases hS2 with
  | nil _ =>
    rw [atX_pole] at hlt
    have hpos : 0 < atX p := slice_atX_pos hS1 hxs (hSp hxs)
    linarith

/-- 具体二盘 `StrictRun 0 [s₁, s₂] 1`：
    两半圆半径均为 `5/16`，圆心分别为 `(5/16, 0)` 与 `(11/16, 0)`，
    共享门 `q = ((1/2, 1/4), (1/2, -1/4))`（3-4-5 勾股数）。 -/
theorem exists_strictRun_unit_two :
    ∃ s₁ s₂ : Step, StrictRun 0 [s₁, s₂] 1 := by
  let θ : ℝ := arcsin (3 / 5)
  have hsin : sin θ = 3 / 5 := sin_arcsin (by norm_num) (by norm_num)
  have hcos : cos θ = 4 / 5 := by
    rw [cos_arcsin]
    have : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [this, sqrt_sq (by norm_num)]
  have hθ_pos : 0 ≤ θ := arcsin_nonneg.mpr (by norm_num)
  have hθ_le : θ ≤ π / 2 := arcsin_le_pi_div_two _
  let q : Sites := fun i => xy (1 / 2) (if i then 1 / 4 else -(1 / 4))
  let d₁ : DiskData (pole 0) q := {
    x := 5 / 16
    r := 5 / 16
    a := π / 2
    hr := by norm_num
    ha := by linarith [pi_pos]
    bound := by linarith [pi_pos]
    u := fun _ => -(π / 2)
    v := fun _ => θ
    lo := fun i => by cases i <;> simp [radian]
    order := fun _ => by linarith [pi_pos]
    hi := fun i => by cases i <;> simp [radian] <;> linarith [hθ_le]
    start := fun i => by
      cases i <;> apply PiLp.ext <;> intro k <;> fin_cases k <;>
        simp [pole, xyArc, radian, cos_pi_div_two, sin_pi_div_two, cos_neg, sin_neg]
    stop := fun i => by
      cases i <;> apply PiLp.ext <;> intro k <;> fin_cases k <;>
        simp [q, xyArc, radian, hsin, hcos, cos_pi_div_two] <;> norm_num
  }
  let d₂ : DiskData q (pole 1) := {
    x := 11 / 16
    r := 5 / 16
    a := π / 2
    hr := by norm_num
    ha := by linarith [pi_pos]
    bound := by linarith [pi_pos]
    u := fun _ => -θ
    v := fun _ => π / 2
    lo := fun i => by cases i <;> simp [radian] <;> linarith [hθ_le]
    order := fun _ => by linarith [pi_pos]
    hi := fun i => by cases i <;> simp [radian]; linarith [pi_pos]
    start := fun i => by
      cases i <;> apply PiLp.ext <;> intro k <;> fin_cases k <;>
        (simp [q, xyArc, radian, hsin, hcos, cos_pi_div_two, cos_neg, sin_neg]; norm_num)
    stop := fun i => by
      cases i <;> apply PiLp.ext <;> intro k <;> fin_cases k <;>
        simp [pole, xyArc, radian, cos_pi_div_two, sin_pi_div_two]
      all_goals norm_num
  }
  have hq : SplitGate q := by
    constructor <;> simp [q]
  have hqX : atX q = 1 / 2 := by
    simp [atX, q]; norm_num
  have hlx : d₁.leftX = 0 := by
    simp [DiskData.leftX, d₁, sin_pi_div_two]
  have hrx : d₂.rightX = 1 := by
    simp [DiskData.rightX, d₂, sin_pi_div_two]; norm_num
  have htail0 : StrictTail d₁.x q [d₂.resetRight.cost] d₂.rightX :=
    StrictTail.last d₂ (by norm_num [d₁, d₂]) (by rw [hqX, hrx]; norm_num)
  have htail : StrictTail d₁.x q [d₂.resetRight.cost] 1 :=
    Eq.mp (congrArg (fun R => StrictTail d₁.x q [d₂.resetRight.cost] R) hrx) htail0
  have hrun0 : StrictRun d₁.leftX [d₁.resetLeft.cost, d₂.resetRight.cost] 1 :=
    StrictRun.first d₁ hq (by rw [hlx, hqX]; norm_num) htail
  have hrun : StrictRun 0 [d₁.resetLeft.cost, d₂.resetRight.cost] 1 :=
    Eq.mp (congrArg (fun L => StrictRun L [d₁.resetLeft.cost, d₂.resetRight.cost] 1) hlx) hrun0
  exact ⟨d₁.resetLeft.cost, d₂.resetRight.cost, hrun⟩

/-- `Round18.md` B 组原字面陈述（末尾写 `atX p < atX q`）在 Lean 中严格为假。 -/
theorem split_unit_literal_false :
    ¬ (∀ {xs ys : List Step} {s : Step}, StrictRun 0 (xs ++ s :: ys) 1 →
      ∃ p q, ∃ d : DiskData p q,
        s = d.cost ∧ Good d ∧ Ends p ∧ Ends q ∧
        (xs ≠ [] → SplitGate p) ∧ (ys ≠ [] → SplitGate q) ∧
        Slice 0 d.x (pole 0) xs p ∧ Slice d.x 1 q ys (pole 1) ∧
        atX p < atX q) := by
  intro hall
  obtain ⟨s₁, s₂, hrun⟩ := exists_strictRun_unit_two
  exact split_unit_last_impossible (xs := [s₁]) (s := s₂) hrun (hall hrun)

#print axioms gateX_pole
#print axioms gateX_of_splitGate
#print axioms atX_pole
#print axioms slice_of_strictTail
#print axioms split_tail
#print axioms split_run
#print axioms split_unit
#print axioms split_unit_internal
#print axioms split_unit_first
#print axioms split_unit_last
#print axioms disk_leftX_of_pole
#print axioms slice_atX_pos
#print axioms split_unit_last_impossible
#print axioms exists_strictRun_unit_two
#print axioms split_unit_literal_false

end
end DT.Lean18B
