import Strict
open Real
open scoped RealInnerProductSpace

namespace DT.Ladder.Lean15A
noncomputable section

/-! # Lean15A：峰值几何——`StrictRun` 同步归纳绑定与峰值圆入出法向异号定理

本模块修正 `Lean14A.strictRun_peak_opposite_normals` 的绑定缺口：
在 `Lean14A.lean` 中，
- `StrictRunGeom L R os` 未引用输入步列表 `ss`，也未绑定各圆盘的 `DiskData`、半径、半角或门；
- `strictRun_has_center_geom` 与 `strictRun_peak_opposite_normals` 仅返回
  `∃ (os : List P) (g : StrictRunGeom L R os), ...`，
  结论中的 `os` 与输入 `ss` 没有任何数学关联（甚至没有相同长度约束）。

本模块采用**同步归纳关系** `StrictTailSync` / `StrictRunSync`：
1. 以 `BoundDisk` 记录每个实际圆盘的入口门 `inGate`、出口门 `outGate` 与生效 `DiskData`
   （首盘为 `d.resetLeft`，内部盘为 `d`，末盘为 `d.resetRight`），并定义
   `BoundDisk.step b := b.d.cost`；
2. 证明双向等价 `strictTail_iff_sync` 与 `strictRun_iff_sync`，说明同步关系与原
   `StrictTail` / `StrictRun` 完全同构、未添加任何额外假设；
3. 从 `StrictRunSync L ss R bs` 导出完整的逐项绑定性质：
   - `bs.map BoundDisk.step = ss`（严格列表相等，而非仅长度相等）；
   - 首盘入口门为 `pole L` 且 `leftX = L`，末盘出口门为 `pole R` 且 `rightX = R`；
   - 相邻两盘共享同一个内部 `SplitGate` 门（`bs[j].outGate = bs[j+1].inGate`）；
   - 每盘满足 `0 < r ∧ 0 < a ∧ a < π`，且圆心到自身入口/出口门两站点距离均等于 `r`；
   - 每道内部门的圆心差向量垂直于该共享门弦 `q true - q false`；
   - 每道内部门的轴交点 `atX` 严格落于相邻两盘开区间 `(leftX, rightX)` 内且严格递增；
   - 扩充中心序列 `xy L 0 :: bs.map BoundDisk.ctr ++ [xy R 0]` 横坐标严格递增；
4. 证明**同一条输入链 `ss`** 的峰值定理 `strictRun_peak_opposite_normals`：
   返回与 `ss` 同步绑定的 `bs : List BoundDisk`（满足 `StrictRunSync L ss R bs` 与
   `bs.map BoundDisk.step = ss`）及峰值下标 `k < bs.length`，使得 `ss[k] = bs[k].d.cost`，
   并在 `bs[k]` 处给出单位入出前向法向的弱异号、显式左右虚拟门公式、显式共享内部门正交性
   以及与扩充中心序列下标 `k + 1` 的精确对应。
-/

/-- 单个真实圆盘条目：绑定入口门、出口门以及生效 `DiskData`（从而确定圆心、半径、半角、弧角与 `Step`）。 -/
structure BoundDisk where
  inGate : Sites
  outGate : Sites
  d : DiskData inGate outGate

namespace BoundDisk

def x (b : BoundDisk) : ℝ := b.d.x
def r (b : BoundDisk) : ℝ := b.d.r
def a (b : BoundDisk) : ℝ := b.d.a
def ctr (b : BoundDisk) : P := b.d.ctr
def leftX (b : BoundDisk) : ℝ := b.d.leftX
def rightX (b : BoundDisk) : ℝ := b.d.rightX
def step (b : BoundDisk) : Step := b.d.cost

end BoundDisk

/-- 同步归纳关系：记录 `StrictTail x p ss R` 每一步的实际圆盘、圆心、半径、门与 `Step`。 -/
inductive StrictTailSync : ℝ → Sites → List Step → ℝ → List BoundDisk → Prop
| last {x : ℝ} {p q : Sites} (d : DiskData p q) :
    x < d.x → atX p < d.rightX →
    StrictTailSync x p [d.resetRight.cost] d.rightX
      [⟨p, pole d.rightX, d.resetRight⟩]
| next {x v : ℝ} {p q : Sites} {ss : List Step} {bs : List BoundDisk}
    (d : DiskData p q) :
    x < d.x → SplitGate q → atX p < atX q →
    StrictTailSync d.x q ss v bs →
    StrictTailSync x p (d.cost :: ss) v (⟨p, q, d⟩ :: bs)

/-- 同步归纳关系：记录 `StrictRun L ss R` 每一步的实际圆盘、圆心、半径、门与 `Step`。 -/
inductive StrictRunSync : ℝ → List Step → ℝ → List BoundDisk → Prop
| first {v : ℝ} {p q : Sites} {ss : List Step} {bs : List BoundDisk}
    (d : DiskData p q) :
    SplitGate q → d.leftX < atX q →
    StrictTailSync d.x q ss v bs →
    StrictRunSync d.leftX (d.resetLeft.cost :: ss) v
      (⟨pole d.leftX, q, d.resetLeft⟩ :: bs)

/-! ## 基础向量与几何辅助引理 -/

/-- 非零向量的单位化 -/
def unitVec (v : P) : P := (‖v‖)⁻¹ • v

theorem unitVec_norm {v : P} (hv : v ≠ 0) : ‖unitVec v‖ = 1 := by
  unfold unitVec
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem vec_ne_zero_of_x_pos {v : P} (hx : 0 < v 0) : v ≠ 0 := by
  intro h
  rw [h] at hx
  simp at hx

theorem unitVec_x_pos {v : P} (hx : 0 < v 0) : 0 < unitVec v 0 := by
  unfold unitVec
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (vec_ne_zero_of_x_pos hx))) hx

theorem unitVec_y_mul_nonpos {u v : P} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u 1 * v 1 ≤ 0) : unitVec u 1 * unitVec v 1 ≤ 0 := by
  unfold unitVec
  simp only [PiLp.smul_apply, smul_eq_mul]
  have h1 : 0 < (‖u‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu)
  have h2 : 0 < (‖v‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  have heq : (‖u‖)⁻¹ * u 1 * ((‖v‖)⁻¹ * v 1) = ((‖u‖)⁻¹ * (‖v‖)⁻¹) * (u 1 * v 1) := by ring
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos h1 h2).le h

theorem unitVec_y_nonneg {w : P} (hw : 0 ≤ w 1) : 0 ≤ unitVec w 1 := by
  unfold unitVec
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg w)) hw

theorem unitVec_y_nonpos {w : P} (hw : w 1 ≤ 0) : unitVec w 1 ≤ 0 := by
  unfold unitVec
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg w)) hw

theorem split_stop_bounds {p q : Sites} (d : DiskData p q) (hq : SplitGate q) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hq.1
      rw [d.stop true] at hy
      simp [xyArc, ← h0] at hy
    · exact hlt
  have ha : 0 < d.a := by
    rcases d.ha.eq_or_lt with h0 | hlt
    · have hv_lo := (d.lo true).trans (d.order true)
      have hv_hi := d.hi true
      simp [radian, ← h0] at hv_lo hv_hi
      have hv : d.v true = 0 := le_antisymm hv_hi hv_lo
      have hy := hq.1
      rw [d.stop true] at hy
      simp [xyArc, radian, ← h0, hv] at hy
    · exact hlt
  have hapi : d.a < π := by
    rcases d.bound.eq_or_lt with hpi | hlt
    · have hv_lo := (d.lo false).trans (d.order false)
      have hv_hi := d.hi false
      simp [radian, hpi] at hv_lo hv_hi
      have hv : d.v false = 0 := le_antisymm hv_hi hv_lo
      have hy := hq.2
      rw [d.stop false] at hy
      simp [xyArc, radian, hpi, hv] at hy
    · exact hlt
  exact ⟨hr, ha, hapi⟩

theorem split_start_bounds {p q : Sites} (d : DiskData p q) (hp : SplitGate p) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hp.1
      rw [d.start true] at hy
      simp [xyArc, ← h0] at hy
    · exact hlt
  have ha : 0 < d.a := by
    rcases d.ha.eq_or_lt with h0 | hlt
    · have hu_lo := d.lo true
      have hu_hi := (d.order true).trans (d.hi true)
      simp [radian, ← h0] at hu_lo hu_hi
      have hu : d.u true = 0 := le_antisymm hu_hi hu_lo
      have hy := hp.1
      rw [d.start true] at hy
      simp [xyArc, radian, ← h0, hu] at hy
    · exact hlt
  have hapi : d.a < π := by
    rcases d.bound.eq_or_lt with hpi | hlt
    · have hu_lo := d.lo false
      have hu_hi := (d.order false).trans (d.hi false)
      simp [radian, hpi] at hu_lo hu_hi
      have hu : d.u false = 0 := le_antisymm hu_hi hu_lo
      have hy := hp.2
      rw [d.start false] at hy
      simp [xyArc, radian, hpi, hu] at hy
    · exact hlt
  exact ⟨hr, ha, hapi⟩

theorem leftX_lt_x_of_pos {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (ha : 0 < d.a) (hapi : d.a < π) : d.leftX < d.x := by
  unfold DiskData.leftX
  linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha hapi)]

theorem x_lt_rightX_of_pos {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (ha : 0 < d.a) (hapi : d.a < π) : d.x < d.rightX := by
  unfold DiskData.rightX
  linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha hapi)]

theorem virtual_left_vec {p q : Sites} (d : DiskData p q) :
    d.ctr - xy d.leftX 0 = xy (d.r * sin d.a) (-d.r * cos d.a) := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [DiskData.ctr, DiskData.leftX]

theorem virtual_left_norm {p q : Sites} (d : DiskData p q) :
    ‖d.ctr - xy d.leftX 0‖ = d.r := by
  have hsq : ‖d.ctr - xy d.leftX 0‖ ^ 2 = d.r ^ 2 := by
    rw [virtual_left_vec, norm2, xy0, xy1]
    nlinarith [sin_sq_add_cos_sq d.a]
  exact (sq_eq_sq₀ (norm_nonneg _) d.hr).mp hsq

theorem virtual_left_unitVec {p q : Sites} (d : DiskData p q) (hr : 0 < d.r) :
    unitVec (d.ctr - xy d.leftX 0) = xy (sin d.a) (-cos d.a) := by
  unfold unitVec
  rw [virtual_left_norm, virtual_left_vec]
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hr.ne']

theorem virtual_right_vec {p q : Sites} (d : DiskData p q) :
    xy d.rightX 0 - d.ctr = xy (d.r * sin d.a) (d.r * cos d.a) := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [DiskData.ctr, DiskData.rightX]

theorem virtual_right_norm {p q : Sites} (d : DiskData p q) :
    ‖xy d.rightX 0 - d.ctr‖ = d.r := by
  have hsq : ‖xy d.rightX 0 - d.ctr‖ ^ 2 = d.r ^ 2 := by
    rw [virtual_right_vec, norm2, xy0, xy1]
    nlinarith [sin_sq_add_cos_sq d.a]
  exact (sq_eq_sq₀ (norm_nonneg _) d.hr).mp hsq

theorem virtual_right_unitVec {p q : Sites} (d : DiskData p q) (hr : 0 < d.r) :
    unitVec (xy d.rightX 0 - d.ctr) = xy (sin d.a) (cos d.a) := by
  unfold unitVec
  rw [virtual_right_norm, virtual_right_vec]
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hr.ne']

theorem inner_perp_of_equidist {c₁ c₂ a b : P}
    (h1 : dist c₁ a = dist c₁ b) (h2 : dist c₂ a = dist c₂ b) :
    ⟪c₂ - c₁, a - b⟫ = 0 := by
  have e1 : dist c₁ a ^ 2 = dist c₁ b ^ 2 := by rw [h1]
  have e2 : dist c₂ a ^ 2 = dist c₂ b ^ 2 := by rw [h2]
  simp only [dist_eq_norm, norm_sub_sq_real] at e1 e2
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

theorem pairwise_cons_of_lt_head {a : P} {xs : List P}
    (hne : 0 < xs.length)
    (hord : xs.Pairwise (fun x y => x 0 < y 0))
    (h0 : a 0 < (xs[0]'hne) 0) :
    (a :: xs).Pairwise (fun x y => x 0 < y 0) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_, hord⟩
  intro z hz
  have hpw := List.pairwise_iff_getElem.mp hord
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
  by_cases hiz : idx = 0
  · subst hiz; exact h0
  · exact lt_trans h0 (hpw 0 idx hne hidx (Nat.pos_of_ne_zero hiz))

/-! ## `StrictTail`/`StrictRun` 与同步归纳关系的双向等价 -/

theorem strictTailSync_of_strictTail {x R : ℝ} {p : Sites} {ss : List Step}
    (h : StrictTail x p ss R) :
    ∃ bs : List BoundDisk, StrictTailSync x p ss R bs := by
  induction h with
  | last d hxd hpx =>
    exact ⟨_, StrictTailSync.last d hxd hpx⟩
  | next d hxd hq hpq _ ih =>
    obtain ⟨bs, hbs⟩ := ih
    exact ⟨_, StrictTailSync.next d hxd hq hpq hbs⟩

theorem strictTail_of_strictTailSync {x R : ℝ} {p : Sites} {ss : List Step} {bs : List BoundDisk}
    (h : StrictTailSync x p ss R bs) : StrictTail x p ss R := by
  induction h with
  | last d hxd hpx => exact StrictTail.last d hxd hpx
  | next d hxd hq hpq _ ih => exact StrictTail.next d hxd hq hpq ih

theorem strictTail_iff_sync {x R : ℝ} {p : Sites} {ss : List Step} :
    StrictTail x p ss R ↔ ∃ bs : List BoundDisk, StrictTailSync x p ss R bs :=
  ⟨strictTailSync_of_strictTail, fun ⟨_, h⟩ => strictTail_of_strictTailSync h⟩

theorem strictRunSync_of_strictRun {L R : ℝ} {ss : List Step}
    (h : StrictRun L ss R) :
    ∃ bs : List BoundDisk, StrictRunSync L ss R bs := by
  cases h with
  | first d hq hlx ht =>
    obtain ⟨bs, hbs⟩ := strictTailSync_of_strictTail ht
    exact ⟨_, StrictRunSync.first d hq hlx hbs⟩

theorem strictRun_of_strictRunSync {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) : StrictRun L ss R := by
  cases h with
  | first d hq hlx ht => exact StrictRun.first d hq hlx (strictTail_of_strictTailSync ht)

theorem strictRun_iff_sync {L R : ℝ} {ss : List Step} :
    StrictRun L ss R ↔ ∃ bs : List BoundDisk, StrictRunSync L ss R bs :=
  ⟨strictRunSync_of_strictRun, fun ⟨_, h⟩ => strictRun_of_strictRunSync h⟩

/-! ## `StrictTailSync` / `StrictRunSync` 逐项绑定性质 -/

theorem StrictTailSync.steps_eq {x R : ℝ} {p : Sites} {ss : List Step} {bs : List BoundDisk}
    (h : StrictTailSync x p ss R bs) : bs.map BoundDisk.step = ss := by
  induction h with
  | last _ _ _ => rfl
  | next _ _ _ _ _ ih => simp [BoundDisk.step, ih]

theorem StrictRunSync.steps_eq {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) : bs.map BoundDisk.step = ss := by
  cases h with
  | first _ _ _ ht => simp [BoundDisk.step, ht.steps_eq]

theorem StrictTailSync.length_eq {x R : ℝ} {p : Sites} {ss : List Step} {bs : List BoundDisk}
    (h : StrictTailSync x p ss R bs) : bs.length = ss.length := by
  simpa using congrArg List.length h.steps_eq

theorem StrictRunSync.length_eq {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) : bs.length = ss.length := by
  simpa using congrArg List.length h.steps_eq

theorem StrictTailSync.nonempty {x R : ℝ} {p : Sites} {ss : List Step} {bs : List BoundDisk}
    (h : StrictTailSync x p ss R bs) : 1 ≤ bs.length := by
  cases h <;> simp

theorem StrictRunSync.two_le {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) : 2 ≤ bs.length := by
  cases h with
  | first _ _ _ ht =>
    have := ht.nonempty
    simp only [List.length_cons]
    omega

theorem StrictRunSync.step_getElem {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) (j : ℕ) (hj : j < bs.length) :
    ss[j]'(by rw [← h.length_eq]; exact hj) = bs[j].d.cost := by
  have heq := h.steps_eq
  calc ss[j]'(by rw [← h.length_eq]; exact hj)
      = (bs.map BoundDisk.step)[j]'(by simp [hj]) := by simp [heq]
    _ = bs[j].d.cost := by simp [BoundDisk.step]

/-- 尾链完整逐项几何性质（保留原始列表 `bs` 上的所有门、圆心、半径、半角与相邻正交关系） -/
theorem StrictTailSync.geom_props {x R : ℝ} {p : Sites} {ss : List Step} {bs : List BoundDisk}
    (hp : SplitGate p) (h : StrictTailSync x p ss R bs) :
    1 ≤ bs.length ∧
    (bs[0]'(h.nonempty)).inGate = p ∧
    x < (bs[0]'(h.nonempty)).x ∧
    (bs[bs.length - 1]'(by have := h.nonempty; omega)).outGate = pole R ∧
    (bs[bs.length - 1]'(by have := h.nonempty; omega)).rightX = R ∧
    (∀ (j : ℕ) (hj : j < bs.length),
      0 < bs[j].r ∧ 0 < bs[j].a ∧ bs[j].a < π ∧
      bs[j].leftX < bs[j].x ∧ bs[j].x < bs[j].rightX) ∧
    (∀ (j : ℕ) (hj : j + 1 < bs.length),
      bs[j].outGate = bs[j + 1].inGate ∧
      SplitGate bs[j].outGate ∧
      bs[j].x < bs[j + 1].x ∧
      atX bs[j].inGate < atX bs[j].outGate ∧
      bs[j].leftX < atX bs[j].outGate ∧
      atX bs[j].outGate < bs[j].rightX ∧
      ⟪bs[j + 1].ctr - bs[j].ctr, bs[j].outGate true - bs[j].outGate false⟫ = 0) ∧
    ((bs.map BoundDisk.ctr) ++ [xy R 0]).Pairwise (fun a b => a 0 < b 0) := by
  induction h with
  | @last x' p' q' d hxd hpx =>
    obtain ⟨hr, ha, hapi⟩ := split_start_bounds d hp
    have hlx := leftX_lt_x_of_pos d hr ha hapi
    have hrx := x_lt_rightX_of_pos d hr ha hapi
    refine ⟨by simp, rfl, hxd, rfl, rfl, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by simp at hj; exact hj
      subst hj0
      exact ⟨hr, ha, hapi, hlx, hrx⟩
    · intro j hj; simp at hj
    · simp only [List.map_singleton, List.cons_append, List.nil_append, List.pairwise_cons,
        List.Pairwise.nil, and_true, List.mem_singleton, forall_eq, BoundDisk.ctr,
        DiskData.ctr, xy0, DiskData.resetRight]
      exact ⟨hrx, by simp⟩
  | @next x' v p' q' ss' bs' d hxd hq hpq htail ih =>
    obtain ⟨hlen, hin0, hx0, hout_last, hrx_last, hdeg, hadj, hord⟩ := ih hq
    obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
    have hlx := leftX_lt_x_of_pos d hr ha hapi
    have hrx := x_lt_rightX_of_pos d hr ha hapi
    have hq_in : d.leftX < atX q' ∧ atX q' < d.rightX :=
      inside_circle d.x d.r d.a d.hr d.ha d.bound hq d.center_stop
    have hlast_eq : (⟨p', q', d⟩ :: bs')[(⟨p', q', d⟩ :: bs').length - 1]'(by simp) =
        bs'[bs'.length - 1]'(by omega) := by
      cases bs' with
      | nil => simp at hlen
      | cons b bs'' => simp
    have hperp0 :
        ⟪(bs'[0]'(by omega)).ctr - d.ctr, q' true - q' false⟫ = 0 := by
      apply inner_perp_of_equidist
        ((d.center_stop true).trans (d.center_stop false).symm)
      have hs := (bs'[0]'(by omega)).d.center_start
      have hgate : (bs'[0]'(by omega)).inGate = q' := hin0
      have e1 : dist (bs'[0]'(by omega)).ctr (q' true) = (bs'[0]'(by omega)).r := by
        simpa [BoundDisk.ctr, BoundDisk.r, hgate] using hs true
      have e2 : dist (bs'[0]'(by omega)).ctr (q' false) = (bs'[0]'(by omega)).r := by
        simpa [BoundDisk.ctr, BoundDisk.r, hgate] using hs false
      exact e1.trans e2.symm
    have hord' : (d.ctr :: (bs'.map BoundDisk.ctr) ++ [xy v 0]).Pairwise (fun a b => a 0 < b 0) :=
      pairwise_cons_of_lt_head (by simp) hord (by
        change d.ctr 0 < (((bs'.map BoundDisk.ctr) ++ [xy v 0])[0]'(by simp)) 0
        rw [List.getElem_append_left (by simp; omega)]
        simpa [BoundDisk.ctr, BoundDisk.x, DiskData.ctr] using hx0)
    refine ⟨by simp, rfl, hxd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlast_eq]; exact hout_last
    · rw [hlast_eq]; exact hrx_last
    · intro j hj
      cases j with
      | zero => exact ⟨hr, ha, hapi, hlx, hrx⟩
      | succ j' => exact hdeg j' (by simpa using hj)
    · intro j hj
      cases j with
      | zero =>
        refine ⟨hin0.symm, hq, ?_, hpq, hq_in.1, hq_in.2, hperp0⟩
        simpa [BoundDisk.x, DiskData.ctr] using hx0
      | succ j' => exact hadj j' (by simpa using hj)
    · simpa [BoundDisk.ctr] using hord'

/-- 主链完整逐项几何性质（全部结论直接陈述在同一条输入链 `ss` 绑定的列表 `bs` 上） -/
theorem StrictRunSync.geom_props {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (h : StrictRunSync L ss R bs) :
    2 ≤ bs.length ∧
    bs.map BoundDisk.step = ss ∧
    (bs[0]'(by have := h.two_le; omega)).inGate = pole L ∧
    (bs[0]'(by have := h.two_le; omega)).leftX = L ∧
    L < atX (bs[0]'(by have := h.two_le; omega)).outGate ∧
    (bs[bs.length - 1]'(by have := h.two_le; omega)).outGate = pole R ∧
    (bs[bs.length - 1]'(by have := h.two_le; omega)).rightX = R ∧
    (∀ (j : ℕ) (hj : j < bs.length),
      0 < bs[j].r ∧ 0 < bs[j].a ∧ bs[j].a < π ∧
      bs[j].leftX < bs[j].x ∧ bs[j].x < bs[j].rightX ∧
      bs[j].ctr = xy bs[j].x (-bs[j].r * cos bs[j].a) ∧
      (∀ i, dist bs[j].ctr (bs[j].inGate i) = bs[j].r) ∧
      (∀ i, dist bs[j].ctr (bs[j].outGate i) = bs[j].r)) ∧
    (∀ (j : ℕ) (hj : j + 1 < bs.length),
      bs[j].outGate = bs[j + 1].inGate ∧
      SplitGate bs[j].outGate ∧
      bs[j].x < bs[j + 1].x ∧
      bs[j].leftX < atX bs[j].outGate ∧
      atX bs[j].outGate < bs[j].rightX ∧
      ⟪bs[j + 1].ctr - bs[j].ctr, bs[j].outGate true - bs[j].outGate false⟫ = 0) ∧
    (xy L 0 :: bs.map BoundDisk.ctr ++ [xy R 0]).Pairwise (fun a b => a 0 < b 0) := by
  cases h with
  | @first _ p q ss' bs' d hq hlx htail =>
    obtain ⟨hlen, hin0, hx0, hout_last, hrx_last, hdeg, hadj, hord⟩ := htail.geom_props hq
    obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
    have hlx_lt := leftX_lt_x_of_pos d hr ha hapi
    have hrx_lt := x_lt_rightX_of_pos d hr ha hapi
    have hq_in : d.leftX < atX q ∧ atX q < d.rightX :=
      inside_circle d.x d.r d.a d.hr d.ha d.bound hq d.center_stop
    let b0 : BoundDisk := ⟨pole d.leftX, q, d.resetLeft⟩
    have hlast_eq : (b0 :: bs')[(b0 :: bs').length - 1]'(by simp) =
        bs'[bs'.length - 1]'(by omega) := by
      cases bs' with
      | nil => simp at hlen
      | cons b bs'' => simp
    have hperp0 :
        ⟪(bs'[0]'(by omega)).ctr - d.ctr, q true - q false⟫ = 0 := by
      apply inner_perp_of_equidist
        ((d.center_stop true).trans (d.center_stop false).symm)
      have hs := (bs'[0]'(by omega)).d.center_start
      have e1 : dist (bs'[0]'(by omega)).ctr (q true) = (bs'[0]'(by omega)).r := by
        simpa [BoundDisk.ctr, BoundDisk.r, hin0] using hs true
      have e2 : dist (bs'[0]'(by omega)).ctr (q false) = (bs'[0]'(by omega)).r := by
        simpa [BoundDisk.ctr, BoundDisk.r, hin0] using hs false
      exact e1.trans e2.symm
    have hord_tail : (d.ctr :: (bs'.map BoundDisk.ctr) ++ [xy R 0]).Pairwise (fun a b => a 0 < b 0) :=
      pairwise_cons_of_lt_head (by simp) hord (by
        change d.ctr 0 < (((bs'.map BoundDisk.ctr) ++ [xy R 0])[0]'(by simp)) 0
        rw [List.getElem_append_left (by simp; omega)]
        simpa [BoundDisk.ctr, BoundDisk.x, DiskData.ctr] using hx0)
    have hord_all :
        (xy d.leftX 0 :: (d.ctr :: (bs'.map BoundDisk.ctr)) ++ [xy R 0]).Pairwise
          (fun a b => a 0 < b 0) :=
      pairwise_cons_of_lt_head (by simp) hord_tail (by
        simpa [DiskData.ctr] using hlx_lt)
    have hsteps : (b0 :: bs').map BoundDisk.step = d.resetLeft.cost :: ss' := by
      simp [b0, BoundDisk.step, htail.steps_eq]
    refine ⟨by simp; omega, hsteps, rfl, rfl, hlx, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlast_eq]; exact hout_last
    · rw [hlast_eq]; exact hrx_last
    · intro j hj
      cases j with
      | zero =>
        refine ⟨hr, ha, hapi, hlx_lt, hrx_lt, rfl, ?_, ?_⟩
        · intro i; exact d.resetLeft.center_start i
        · intro i; exact d.resetLeft.center_stop i
      | succ j' =>
        have hj' : j' < bs'.length := by simpa using hj
        obtain ⟨hrj, haj, hapij, hlxj, hrxj⟩ := hdeg j' hj'
        exact ⟨hrj, haj, hapij, hlxj, hrxj, rfl,
          fun i => bs'[j'].d.center_start i,
          fun i => bs'[j'].d.center_stop i⟩
    · intro j hj
      cases j with
      | zero =>
        refine ⟨hin0.symm, hq, ?_, hq_in.1, hq_in.2, hperp0⟩
        simpa [b0, BoundDisk.x, DiskData.resetLeft] using hx0
      | succ j' =>
        have hj' : j' + 1 < bs'.length := by simpa using hj
        obtain ⟨hsh, hsp, hxlt, _, hleft, hright, hpp⟩ := hadj j' hj'
        exact ⟨hsh, hsp, hxlt, hleft, hright, hpp⟩
    · simpa [b0, BoundDisk.ctr, DiskData.ctr, DiskData.resetLeft] using hord_all

/-! ## 通用峰值引理 -/

theorem peak_normal_opposite_general (pts : List P)
    (hlen : 3 ≤ pts.length)
    (hord : pts.Pairwise (fun a b => a 0 < b 0))
    (hL : (pts[0]'(by omega)) 1 = 0)
    (hR : (pts[pts.length - 1]'(by omega)) 1 = 0) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < pts.length),
      let u := pts[k]'(by omega) - pts[k - 1]'(by omega)
      let v := pts[k + 1]'(by omega) - pts[k]'(by omega)
      (∀ (j : ℕ) (_ : 1 ≤ j) (hj2 : j + 1 < pts.length),
        |(pts[j]'(by omega)) 1| ≤ |(pts[k]'(by omega)) 1|) ∧
      ‖unitVec u‖ = 1 ∧ ‖unitVec v‖ = 1 ∧
      0 < unitVec u 0 ∧ 0 < unitVec v 0 ∧
      unitVec u 1 * unitVec v 1 ≤ 0 ∧
      (0 ≤ (pts[k]'(by omega)) 1 → 0 ≤ unitVec u 1 ∧ unitVec v 1 ≤ 0) ∧
      ((pts[k]'(by omega)) 1 ≤ 0 → unitVec u 1 ≤ 0 ∧ 0 ≤ unitVec v 1) := by
  let S : Finset ℕ := Finset.Icc 1 (pts.length - 2)
  have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let hfun : ℕ → ℝ := fun j => if hj : j < pts.length then |(pts[j]'hj) 1| else 0
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S hfun hS
  have hk_bounds := Finset.mem_Icc.mp hkS
  have hk1 : 1 ≤ k := hk_bounds.1
  have hk2 : k + 1 < pts.length := by omega
  have hfk : hfun k = |(pts[k]'(by omega)) 1| := by simp [hfun, show k < pts.length by omega]
  have hmax : ∀ (j : ℕ) (_ : 1 ≤ j) (hj2 : j + 1 < pts.length),
      |(pts[j]'(by omega)) 1| ≤ |(pts[k]'(by omega)) 1| := by
    intro j hj1 hj2
    have hjS : j ∈ S := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
    have h := hkmax j hjS
    have hfj : hfun j = |(pts[j]'(by omega)) 1| := by simp [hfun, show j < pts.length by omega]
    linarith
  have hprev_le : |(pts[k - 1]'(by omega)) 1| ≤ |(pts[k]'(by omega)) 1| := by
    by_cases h0 : k - 1 = 0
    · have : (pts[k - 1]'(by omega)) 1 = 0 := by simpa [h0] using hL
      rw [this, abs_zero]
      exact abs_nonneg _
    · exact hmax (k - 1) (by omega) (by omega)
  have hnext_le : |(pts[k + 1]'(by omega)) 1| ≤ |(pts[k]'(by omega)) 1| := by
    by_cases hlast : k + 1 = pts.length - 1
    · have : (pts[k + 1]'(by omega)) 1 = 0 := by simpa [hlast] using hR
      rw [this, abs_zero]
      exact abs_nonneg _
    · exact hmax (k + 1) (by omega) (by omega)
  let u := pts[k]'(by omega) - pts[k - 1]'(by omega)
  let v := pts[k + 1]'(by omega) - pts[k]'(by omega)
  have hpw := List.pairwise_iff_getElem.mp hord
  have hu0 : 0 < u 0 := by
    have := hpw (k - 1) k (by omega) (by omega) (by omega)
    change 0 < (pts[k]'(by omega)) 0 - (pts[k - 1]'(by omega)) 0
    linarith
  have hv0 : 0 < v 0 := by
    have := hpw k (k + 1) (by omega) (by omega) (by omega)
    change 0 < (pts[k + 1]'(by omega)) 0 - (pts[k]'(by omega)) 0
    linarith
  have hune : u ≠ 0 := vec_ne_zero_of_x_pos hu0
  have hvne : v ≠ 0 := vec_ne_zero_of_x_pos hv0
  have hu1_pos_case : 0 ≤ (pts[k]'(by omega)) 1 → 0 ≤ u 1 ∧ v 1 ≤ 0 := by
    intro hpk
    have hp := abs_le.mp (by rwa [abs_of_nonneg hpk] at hprev_le)
    have hn := abs_le.mp (by rwa [abs_of_nonneg hpk] at hnext_le)
    constructor <;> (simp only [u, v, PiLp.sub_apply]; linarith)
  have hu1_neg_case : (pts[k]'(by omega)) 1 ≤ 0 → u 1 ≤ 0 ∧ 0 ≤ v 1 := by
    intro hpk
    have hp := abs_le.mp (by rwa [abs_of_nonpos hpk] at hprev_le)
    have hn := abs_le.mp (by rwa [abs_of_nonpos hpk] at hnext_le)
    constructor <;> (simp only [u, v, PiLp.sub_apply]; linarith)
  refine ⟨k, hk1, hk2, hmax, unitVec_norm hune, unitVec_norm hvne,
    unitVec_x_pos hu0, unitVec_x_pos hv0, ?_, ?_, ?_⟩
  · rcases le_total 0 ((pts[k]'(by omega)) 1) with hpos | hneg
    · obtain ⟨h1, h2⟩ := hu1_pos_case hpos
      exact unitVec_y_mul_nonpos hune hvne (mul_nonpos_of_nonneg_of_nonpos h1 h2)
    · obtain ⟨h1, h2⟩ := hu1_neg_case hneg
      exact unitVec_y_mul_nonpos hune hvne (mul_nonpos_of_nonpos_of_nonneg h1 h2)
  · intro hpk
    obtain ⟨h1, h2⟩ := hu1_pos_case hpk
    exact ⟨unitVec_y_nonneg h1, unitVec_y_nonpos h2⟩
  · intro hpk
    obtain ⟨h1, h2⟩ := hu1_neg_case hpk
    exact ⟨unitVec_y_nonpos h1, unitVec_y_nonneg h2⟩

/-! ## 主定理：同一条输入链 `ss` 的峰值圆入出法向异号定理 -/

/-- 由同步链 `StrictRunSync L ss R bs` 直接证明峰值圆（以同一索引 `k < bs.length`
    同时定位 `bs[k]` 与 `ss[k]`）的入出前向单位法向异号、首尾虚拟门显式公式及内部共享门正交性。 -/
theorem strictRunSync_peak_opposite_normals {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∃ (k : ℕ) (hk : k < bs.length),
      let pk := bs[k]
      let prev := if k = 0 then xy L 0 else bs[k - 1].ctr
      let next := if hl : k + 1 = bs.length then xy R 0 else bs[k + 1].ctr
      let n_in := unitVec (pk.ctr - prev)
      let n_out := unitVec (next - pk.ctr)
      let pts := xy L 0 :: bs.map BoundDisk.ctr ++ [xy R 0]
      ss[k]'(by rw [← hs.length_eq]; exact hk) = pk.d.cost ∧
      0 < pk.r ∧ 0 < pk.a ∧ pk.a < π ∧
      pts[k]'(by simp [pts]; omega) = prev ∧
      pts[k + 1]'(by simp [pts]; omega) = pk.ctr ∧
      pts[k + 2]'(by simp [pts]; omega) = next ∧
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |pk.ctr 1|) ∧
      ‖n_in‖ = 1 ∧ ‖n_out‖ = 1 ∧
      0 < n_in 0 ∧ 0 < n_out 0 ∧
      n_in 1 * n_out 1 ≤ 0 ∧
      (0 ≤ pk.ctr 1 → 0 ≤ n_in 1 ∧ n_out 1 ≤ 0) ∧
      (pk.ctr 1 ≤ 0 → n_in 1 ≤ 0 ∧ 0 ≤ n_out 1) ∧
      (k = 0 →
        prev = xy L 0 ∧ pk.inGate = pole L ∧ pk.leftX = L ∧
        n_in = xy (sin pk.a) (-cos pk.a)) ∧
      (k + 1 = bs.length →
        next = xy R 0 ∧ pk.outGate = pole R ∧ pk.rightX = R ∧
        n_out = xy (sin pk.a) (cos pk.a)) ∧
      (∀ (hk0 : 0 < k),
        bs[k - 1].outGate = pk.inGate ∧ SplitGate pk.inGate ∧
        ⟪pk.ctr - bs[k - 1].ctr, pk.inGate true - pk.inGate false⟫ = 0) ∧
      (∀ (hkl : k + 1 < bs.length),
        pk.outGate = bs[k + 1].inGate ∧ SplitGate pk.outGate ∧
        ⟪bs[k + 1].ctr - pk.ctr, pk.outGate true - pk.outGate false⟫ = 0) := by
  obtain ⟨hlen2, _, hin0, hlx0, _, hout_last, hrx_last, hdeg, hadj, hord⟩ := hs.geom_props
  let pts := xy L 0 :: bs.map BoundDisk.ctr ++ [xy R 0]
  have hpts_len : pts.length = bs.length + 2 := by simp [pts]
  have hlen3 : 3 ≤ pts.length := by omega
  have hL0 : (pts[0]'(by omega)) 1 = 0 := by simp [pts]
  have hR0 : (pts[pts.length - 1]'(by omega)) 1 = 0 := by
    have hlast : pts[pts.length - 1]'(by omega) = xy R 0 := by
      calc pts[pts.length - 1]'(by omega)
          = pts[bs.length + 1]'(by omega) := by congr 1; omega
        _ = (bs.map BoundDisk.ctr ++ [xy R 0])[bs.length]'(by simp) := by
            simp only [pts, List.cons_append, List.getElem_cons_succ]
        _ = xy R 0 := by rw [List.getElem_append_right (by simp)]; simp
    rw [hlast]; rfl
  obtain ⟨kp, hkp1, hkp2, hmax, hn1, hn2, hx1, hx2, hmul, hpos_c, hneg_c⟩ :=
    peak_normal_opposite_general pts hlen3 hord hL0 hR0
  let k : ℕ := kp - 1
  have hk_eq : kp = k + 1 := by omega
  have hk : k < bs.length := by omega
  let pk := bs[k]
  let prev := if k = 0 then xy L 0 else bs[k - 1].ctr
  let next := if hl : k + 1 = bs.length then xy R 0 else bs[k + 1].ctr
  have hpts_mid (i : ℕ) (hi : i < bs.length) :
      pts[i + 1]'(by omega) = bs[i].ctr := by
    simp only [pts, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hi])]
    simp
  have hpts_prev : pts[k]'(by omega) = prev := by
    by_cases h0 : k = 0
    · simp only [prev, h0, ↓reduceIte, pts, List.cons_append, List.getElem_cons_zero]
    · have hkm1 : k - 1 < bs.length := by omega
      have h := hpts_mid (k - 1) hkm1
      simp only [prev, h0, ↓reduceIte]
      calc pts[k]'(by omega)
          = pts[(k - 1) + 1]'(by omega) := by congr 1; omega
        _ = bs[k - 1].ctr := h
  have hpts_pk : pts[k + 1]'(by omega) = pk.ctr := hpts_mid k hk
  have hpts_next : pts[k + 2]'(by omega) = next := by
    by_cases hl : k + 1 = bs.length
    · simp only [next, hl, ↓reduceDIte, pts, List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp
    · have hkp1_lt : k + 1 < bs.length := by omega
      simp only [next, hl, ↓reduceDIte]
      exact hpts_mid (k + 1) hkp1_lt
  have hkp_pk : pts[kp]'(by omega) = pk.ctr := by
    calc pts[kp]'(by omega)
        = pts[k + 1]'(by omega) := by congr 1
      _ = pk.ctr := hpts_pk
  have hkp_prev : pts[kp - 1]'(by omega) = prev := by
    calc pts[kp - 1]'(by omega)
        = pts[k]'(by omega) := by congr 1
      _ = prev := hpts_prev
  have hkp_next : pts[kp + 1]'(by omega) = next := by
    calc pts[kp + 1]'(by omega)
        = pts[k + 2]'(by omega) := by congr 1; omega
      _ = next := hpts_next
  obtain ⟨hr, ha, hapi, _, _, _, _, _⟩ := hdeg k hk
  refine ⟨k, hk, hs.step_getElem k hk, hr, ha, hapi,
    hpts_prev, hpts_pk, hpts_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h := hmax (j + 1) (by omega) (by omega)
    rw [hpts_mid j hj, hkp_pk] at h
    exact h
  · rw [hkp_pk, hkp_prev] at hn1; exact hn1
  · rw [hkp_next, hkp_pk] at hn2; exact hn2
  · rw [hkp_pk, hkp_prev] at hx1; exact hx1
  · rw [hkp_next, hkp_pk] at hx2; exact hx2
  · rw [hkp_pk, hkp_prev, hkp_next] at hmul; exact hmul
  · intro hpk_nn
    have h := hpos_c (by rwa [hkp_pk])
    rw [hkp_pk, hkp_prev, hkp_next] at h; exact h
  · intro hpk_np
    have h := hneg_c (by rwa [hkp_pk])
    rw [hkp_pk, hkp_prev, hkp_next] at h; exact h
  · intro hk0
    have hprev_eq : prev = xy L 0 := by simp [prev, hk0]
    have hpk_eq : pk = bs[0]'(by omega) := by simp [pk, hk0]
    have hgate : pk.inGate = pole L := by rw [hpk_eq]; exact hin0
    have hlx : pk.leftX = L := by rw [hpk_eq]; exact hlx0
    have hn : unitVec (pk.ctr - prev) = xy (sin pk.a) (-cos pk.a) := by
      rw [hprev_eq, ← hlx]
      exact virtual_left_unitVec pk.d hr
    exact ⟨hprev_eq, hgate, hlx, hn⟩
  · intro hkl
    have hnext_eq : next = xy R 0 := by simp [next, hkl]
    have hidx : k = bs.length - 1 := by omega
    have hpk_eq : pk = bs[bs.length - 1]'(by omega) := by simp [pk, hidx]
    have hgate : pk.outGate = pole R := by rw [hpk_eq]; exact hout_last
    have hrx : pk.rightX = R := by rw [hpk_eq]; exact hrx_last
    have hn : unitVec (next - pk.ctr) = xy (sin pk.a) (cos pk.a) := by
      rw [hnext_eq, ← hrx]
      exact virtual_right_unitVec pk.d hr
    exact ⟨hnext_eq, hgate, hrx, hn⟩
  · intro hk0
    have hj : (k - 1) + 1 < bs.length := by omega
    obtain ⟨hsh, hsp, _, _, _, hpp⟩ := hadj (k - 1) hj
    have hidx : (k - 1) + 1 = k := by omega
    have hsh' : bs[k - 1].outGate = pk.inGate := by simpa [pk, hidx] using hsh
    have hsp' : SplitGate pk.inGate := by rwa [← hsh']
    have hpp' : ⟪pk.ctr - bs[k - 1].ctr, pk.inGate true - pk.inGate false⟫ = 0 := by
      simpa [pk, hidx, hsh'] using hpp
    exact ⟨hsh', hsp', hpp'⟩
  · intro hkl
    obtain ⟨hsh, hsp, _, _, _, hpp⟩ := hadj k hkl
    exact ⟨hsh, hsp, hpp⟩

/-- 修正后的 `StrictRun` 峰值定理：
    返回值 `bs` 通过同步归纳关系 `StrictRunSync L ss R bs` 与输入链 `ss` 逐项严格绑定
    （满足 `bs.map BoundDisk.step = ss` 与 `ss[k] = bs[k].d.cost`），
    并给出同一条输入链在峰值盘 `bs[k]` 处的单位入出前向法向异号、首尾虚拟门显式公式与共享门正交性。 -/
theorem strictRun_peak_opposite_normals {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) :
    ∃ (bs : List BoundDisk) (hs : StrictRunSync L ss R bs) (k : ℕ) (hk : k < bs.length),
      let pk := bs[k]
      let prev := if k = 0 then xy L 0 else bs[k - 1].ctr
      let next := if hl : k + 1 = bs.length then xy R 0 else bs[k + 1].ctr
      let n_in := unitVec (pk.ctr - prev)
      let n_out := unitVec (next - pk.ctr)
      let pts := xy L 0 :: bs.map BoundDisk.ctr ++ [xy R 0]
      bs.map BoundDisk.step = ss ∧
      ss[k]'(by rw [← hs.length_eq]; exact hk) = pk.d.cost ∧
      0 < pk.r ∧ 0 < pk.a ∧ pk.a < π ∧
      pts[k]'(by simp [pts]; omega) = prev ∧
      pts[k + 1]'(by simp [pts]; omega) = pk.ctr ∧
      pts[k + 2]'(by simp [pts]; omega) = next ∧
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |pk.ctr 1|) ∧
      ‖n_in‖ = 1 ∧ ‖n_out‖ = 1 ∧
      0 < n_in 0 ∧ 0 < n_out 0 ∧
      n_in 1 * n_out 1 ≤ 0 ∧
      (0 ≤ pk.ctr 1 → 0 ≤ n_in 1 ∧ n_out 1 ≤ 0) ∧
      (pk.ctr 1 ≤ 0 → n_in 1 ≤ 0 ∧ 0 ≤ n_out 1) ∧
      (k = 0 →
        prev = xy L 0 ∧ pk.inGate = pole L ∧ pk.leftX = L ∧
        n_in = xy (sin pk.a) (-cos pk.a)) ∧
      (k + 1 = bs.length →
        next = xy R 0 ∧ pk.outGate = pole R ∧ pk.rightX = R ∧
        n_out = xy (sin pk.a) (cos pk.a)) ∧
      (∀ (hk0 : 0 < k),
        bs[k - 1].outGate = pk.inGate ∧ SplitGate pk.inGate ∧
        ⟪pk.ctr - bs[k - 1].ctr, pk.inGate true - pk.inGate false⟫ = 0) ∧
      (∀ (hkl : k + 1 < bs.length),
        pk.outGate = bs[k + 1].inGate ∧ SplitGate pk.outGate ∧
        ⟪bs[k + 1].ctr - pk.ctr, pk.outGate true - pk.outGate false⟫ = 0) := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  obtain ⟨k, hk, hrest⟩ := strictRunSync_peak_opposite_normals hs
  exact ⟨bs, hs, k, hk, hs.steps_eq, hrest⟩

#print axioms strictTail_iff_sync
#print axioms strictRun_iff_sync
#print axioms StrictTailSync.steps_eq
#print axioms StrictRunSync.steps_eq
#print axioms StrictRunSync.step_getElem
#print axioms StrictTailSync.geom_props
#print axioms StrictRunSync.geom_props
#print axioms peak_normal_opposite_general
#print axioms strictRunSync_peak_opposite_normals
#print axioms strictRun_peak_opposite_normals

end
end DT.Ladder.Lean15A
