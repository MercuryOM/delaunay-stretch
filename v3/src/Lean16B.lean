import Lean15A
import Lean15C_RadiusBoundTail
import Lean15D
import PeakDisk

/-!
# Lean16B：上界半径总装（`StrictRunSync` → `PeakDisk.peak` → `Lean15C` 全链半径界）

本模块在独立命名空间 `DT.Lean16B` 下完成第十六轮 B 组任务，**不重复** `PeakDisk` 的证明，
直接复用 `Lean15A`、`Lean15C_RadiusBoundTail`、`Lean15D` 与 `PeakDisk` 的已编译 `.olean`：

1. **显式峰值正弦符号接口** `PeakSinOppositeAt b := sin (phiIn b.d) * sin (phiOut b.d) ≤ 0`
   （与 `DT.PeakDisk.peak` 的 `opp` 前提逐字一致，供 A 组无缝对接）。
2. **由 `StrictTailSync` / `StrictRunSync` 直接结构归纳**：
   证明每盘圆心 `b.x ∈ (L, R)`、左右门均存在轴交点 `c_in, c_out ∈ [L, R]` 且 `c_in < c_out`，
   并由此直接导出 `DT.PeakDisk.peak` 所需的两个水平位移界 `|c_in - b.x| < R - L` 与
   `|c_out - b.x| < R - L`（以及弱形式 `≤ R - L`）。
3. **全链半径总装**：
   - 调用 `DT.PeakDisk.peak` 得出峰值盘半径界 `2 * pk.r ≤ 2 * (R - L) + 4 * H₀ + M₀`；
   - 由 `|b.ctr 1| ≤ |pk.ctr 1| ≤ pk.r` 接入 `DT.Lean15C` 的虚拟门与非峰圆半径界引理，
     得出全链每个圆盘的：
     - 统一半径界 `b.r ≤ (R - L) + pk.r + H₀` 与 `2 * b.r ≤ 4 * (R - L) + 6 * H₀ + M₀`；
     - 首末虚拟门盘紧界 `b.r ≤ (R - L) + pk.r`；
     - 双门圆幂恒等式与截面归属 `[b.leftX, b.rightX]`。
   - 同时提供：
     - 针对任意给定峰值下标 `k` 的 `strictRunSync_full_radius_bound_at`；
     - 联合 `Lean15A.strictRunSync_peak_opposite_normals` 自动选取峰值下标的
       `strictRunSync_full_radius_bound` 与直接针对 `StrictRun L ss R` 的 `strictRun_full_radius_bound`。
4. **由总平均轨长自动导出 `H₀` 与 `M₀`**：
   利用 `Arc.chord_bound` 与三角不等式证明每道门满足 `toll g / 2 ≤ chainMeanSum bs / 2`、
   每盘满足 `meanCost b ≤ chainMeanSum bs`，从而给出仅依赖 `PeakSinOppositeAt` 的
   `strictRunSync_radius_bound_of_meanSum`。
5. **接口必要性负测试**：
   显式构造满足 `sin (phiIn d) * sin (phiOut d) > 0` 的 `DiskData`，
   验证缺少峰值正弦异号条件时 `2 * D + 4 * H₀ + M₀ < 2 * d.r`。
-/

namespace DT.Lean16B

open Real
open DT.Ladder
open DT.Ladder.Lean15A
open DT.Lean15C
open DT.Lean15D

noncomputable section

/-! ## 1. 显式峰值正弦符号接口与基础引理 -/

/-- A 组对接接口：圆盘 `b` 的入出法向角正弦弱异号（与 `DT.PeakDisk.peak` 的 `opp` 完全一致）。 -/
def PeakSinOppositeAt (b : BoundDisk) : Prop :=
  sin (phiIn b.d) * sin (phiOut b.d) ≤ 0

/-- 任意圆盘圆心纵坐标绝对值不超过自身半径。 -/
theorem abs_ctr_y_le_r (b : BoundDisk) : |b.ctr 1| ≤ b.r := by
  have hctr : b.ctr 1 = -b.r * cos b.a := rfl
  rw [hctr, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ b.r from b.d.hr)]
  have hcos : |cos b.a| ≤ 1 := abs_cos_le_one b.a
  linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ b.r from b.d.hr)]

/-- 若 `c, x ∈ [L, R]`，则 `|c - x| ≤ R - L`。 -/
theorem abs_sub_le_of_mem_Icc {L R c x : ℝ}
    (hcL : L ≤ c) (hcR : c ≤ R) (hxL : L ≤ x) (hxR : x ≤ R) :
    |c - x| ≤ R - L :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- 若 `c ∈ [L, R]` 且 `x ∈ (L, R)`，则 `|c - x| < R - L`。 -/
theorem abs_sub_lt_of_mem_Icc_Ioo {L R c x : ℝ}
    (hcL : L ≤ c) (hcR : c ≤ R) (hxL : L < x) (hxR : x < R) :
    |c - x| < R - L :=
  abs_lt.mpr ⟨by linarith, by linarith⟩

/-- 门 `g` 满足半门长 `toll g / 2 ≥ 0`。 -/
theorem half_toll_nonneg (g : Sites) : 0 ≤ toll g / 2 :=
  div_nonneg dist_nonneg (by norm_num)

/-! ## 2. 由 `StrictTailSync` / `StrictRunSync` 归纳导出每盘中心与双门轴交点在 `[L, R]` -/

/-- 圆盘中心严格落在 `(L, R)` 内、左右两门轴交点严格有序落在 `[L, R]` 内，
    并直接携带 `DT.PeakDisk.peak` 所需的两个 `dx` 界（严格 `< R - L`）。 -/
def DiskInBox (L R : ℝ) (b : BoundDisk) : Prop :=
  (L < b.x ∧ b.x < R) ∧
  ∃ c_in c_out : ℝ,
    AxisCrossing b.inGate c_in ∧
    AxisCrossing b.outGate c_out ∧
    L ≤ c_in ∧ c_in < c_out ∧ c_out ≤ R ∧
    |c_in - b.x| < R - L ∧ |c_out - b.x| < R - L

/-- 对 `StrictTailSync x p ss R bs` 直接结构归纳：
    所有圆心严格落在 `(x, R)`，所有门轴交点满足 `atX p ≤ c_in < c_out ≤ R`。 -/
theorem strictTailSync_in_box {x R : ℝ} {p : Sites} {ss : List Step} {bs : List BoundDisk}
    (hp : SplitGate p) (ht : StrictTailSync x p ss R bs) :
    x < R ∧
    atX p < R ∧
    ∀ b ∈ bs,
      (x < b.x ∧ b.x < R) ∧
      ∃ c_in c_out : ℝ,
        AxisCrossing b.inGate c_in ∧
        AxisCrossing b.outGate c_out ∧
        atX p ≤ c_in ∧ c_in < c_out ∧ c_out ≤ R := by
  induction ht with
  | @last x' p' q' d hxd hpx =>
    obtain ⟨hr, ha, hapi⟩ := split_start_bounds d hp
    have hxR : d.x < d.rightX := x_lt_rightX_of_pos d hr ha hapi
    refine ⟨hxd.trans hxR, hpx, ?_⟩
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact ⟨⟨hxd, hxR⟩, atX p', d.rightX,
      axisCrossing_of_splitGate hp, axisCrossing_pole d.rightX,
      le_rfl, hpx, le_rfl⟩
  | @next x' v p' q' ss' bs' d hxd hq hpq htail ih =>
    obtain ⟨hx_tail, hq_tail, hmem⟩ := ih hq
    refine ⟨hxd.trans hx_tail, hpq.trans hq_tail, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨⟨hxd, hx_tail⟩, atX p', atX q',
        axisCrossing_of_splitGate hp, axisCrossing_of_splitGate hq,
        le_rfl, hpq, hq_tail.le⟩
    · obtain ⟨⟨hb_lo, hb_hi⟩, c_in, c_out, hc1, hc2, hlo, hlt, hhi⟩ := hmem b hb'
      exact ⟨⟨hxd.trans hb_lo, hb_hi⟩, c_in, c_out,
        hc1, hc2, hpq.le.trans hlo, hlt, hhi⟩

/-- 对 `StrictRunSync L ss R bs` 导出：
    每盘圆心严格在 `(L, R)` 内、双门轴交点在 `[L, R]` 内，
    并直接给出 `DT.PeakDisk.peak` 所需的两个 `dx` 界（`< R - L`）。 -/
theorem strictRunSync_in_box {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    L < R ∧
    (∀ b ∈ bs, DiskInBox L R b) := by
  cases hs with
  | @first v p q ss' bs' d hq hlx htail =>
    obtain ⟨hx_tail, hq_tail, hmem⟩ := strictTailSync_in_box hq htail
    obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
    have hL_x : d.leftX < d.x := leftX_lt_x_of_pos d hr ha hapi
    have hLR : d.leftX < R := hL_x.trans hx_tail
    refine ⟨hLR, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · have hdx1 : |d.leftX - d.x| < R - d.leftX :=
        abs_sub_lt_of_mem_Icc_Ioo le_rfl hLR.le hL_x hx_tail
      have hdx2 : |atX q - d.x| < R - d.leftX :=
        abs_sub_lt_of_mem_Icc_Ioo hlx.le hq_tail.le hL_x hx_tail
      exact ⟨⟨hL_x, hx_tail⟩, d.leftX, atX q,
        axisCrossing_pole d.leftX, axisCrossing_of_splitGate hq,
        le_rfl, hlx, hq_tail.le, hdx1, hdx2⟩
    · obtain ⟨⟨hb_lo, hb_hi⟩, c_in, c_out, hc1, hc2, hlo, hlt, hhi⟩ := hmem b hb'
      have hx1 : d.leftX < b.x := hL_x.trans hb_lo
      have hcinL : d.leftX ≤ c_in := hlx.le.trans hlo
      have hdx1 : |c_in - b.x| < R - d.leftX :=
        abs_sub_lt_of_mem_Icc_Ioo hcinL (hlt.le.trans hhi) hx1 hb_hi
      have hdx2 : |c_out - b.x| < R - d.leftX :=
        abs_sub_lt_of_mem_Icc_Ioo (hcinL.trans hlt.le) hhi hx1 hb_hi
      exact ⟨⟨hx1, hb_hi⟩, c_in, c_out, hc1, hc2, hcinL, hlt, hhi, hdx1, hdx2⟩

/-- 显式导出指定下标圆盘 `bs[j]` 的 `PeakDisk.peak` 两个 `dx` 界（同时含严格 `<` 与弱 `≤`）。 -/
theorem strictRunSync_peak_dx_bounds {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (j : ℕ) (hj : j < bs.length) :
    L < bs[j].x ∧ bs[j].x < R ∧
    ∃ c_in c_out : ℝ,
      AxisCrossing bs[j].inGate c_in ∧
      AxisCrossing bs[j].outGate c_out ∧
      L ≤ c_in ∧ c_in < c_out ∧ c_out ≤ R ∧
      |c_in - bs[j].x| ≤ R - L ∧
      |c_out - bs[j].x| ≤ R - L := by
  have hbox := (strictRunSync_in_box hs).2 bs[j] (List.getElem_mem hj)
  obtain ⟨⟨hx1, hx2⟩, c_in, c_out, hc1, hc2, hlo, hlt, hhi, hd1, hd2⟩ := hbox
  exact ⟨hx1, hx2, c_in, c_out, hc1, hc2, hlo, hlt, hhi, hd1.le, hd2.le⟩

/-- 在 `StrictRunSync` 中，只要所有入口门半门长 `≤ H₀`（且 `0 ≤ H₀`），
    则所有出口门半门长也自动 `≤ H₀`（内部门由相邻共享，末盘出口为 `pole R` 其门长为 0）。 -/
theorem strictRunSync_all_gate_tolls_le {L R H₀ : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (hH : 0 ≤ H₀)
    (hH_in : ∀ (j : ℕ) (hj : j < bs.length), toll bs[j].inGate / 2 ≤ H₀) :
    ∀ (j : ℕ) (hj : j < bs.length),
      toll bs[j].inGate / 2 ≤ H₀ ∧ toll bs[j].outGate / 2 ≤ H₀ := by
  obtain ⟨_, _, _, _, _, hout_last, _, _, hadj, _⟩ := hs.geom_props
  intro j hj
  refine ⟨hH_in j hj, ?_⟩
  by_cases hlast : j + 1 < bs.length
  · have hshare : bs[j].outGate = bs[j + 1].inGate := (hadj j hlast).1
    rw [hshare]
    exact hH_in (j + 1) hlast
  · have hjeq : j = bs.length - 1 := by omega
    have hgate : bs[j].outGate = pole R := by
      have : bs[j] = bs[bs.length - 1]'(by omega) := by simp [hjeq]
      rw [this]; exact hout_last
    rw [hgate]
    simp [toll, pole, hH]

/-! ## 3. 对接 `DT.PeakDisk.peak` 与 `DT.Lean15C` 的全链半径总装定理 -/

/-- 单盘峰值半径界：由 `StrictRunSync` 导出的两个 `dx` 界与显式正弦符号接口，
    **直接调用** `DT.PeakDisk.peak`（不重复证明）。 -/
theorem strictRunSync_peak_radius_bound {L R H₀ M₀ : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs)
    (k : ℕ) (hk : k < bs.length)
    (hH_in : toll bs[k].inGate / 2 ≤ H₀)
    (hH_out : toll bs[k].outGate / 2 ≤ H₀)
    (hsin : PeakSinOppositeAt bs[k])
    (hM : (bs[k].d.cost.rail true + bs[k].d.cost.rail false) / 2 ≤ M₀) :
    2 * bs[k].r ≤ 2 * (R - L) + 4 * H₀ + M₀ := by
  obtain ⟨_, _, c_in, c_out, hc1, hc2, _, _, _, hd1, hd2⟩ :=
    strictRunSync_peak_dx_bounds hs k hk
  exact DT.PeakDisk.peak bs[k].d hc1 hc2 hd1 hd2 hH_in hH_out hsin hM

/-- 全链半径总装主定理（给定峰值下标 `k` 与显式峰值正弦符号接口 `PeakSinOppositeAt bs[k]`）：
    1. 绑定 `bs.map BoundDisk.step = ss` 且 `2 ≤ bs.length`、`L < R`；
    2. 每盘中心与双门轴交点均落在 `[L, R]`，导出两个 `dx` 界；
    3. 调用 `DT.PeakDisk.peak` 得出峰值半径界 `2 * bs[k].r ≤ 2 * (R - L) + 4 * H₀ + M₀`；
    4. 调用 `DT.Lean15C` 得出首末虚拟门紧界 `r ≤ (R - L) + bs[k].r`、
       全链半径界 `r ≤ (R - L) + bs[k].r + H₀` 与 `2 * r ≤ 4 * (R - L) + 6 * H₀ + M₀`，
       以及每盘双侧圆幂恒等式与截面归属。 -/
theorem strictRunSync_full_radius_bound_at {L R H₀ M₀ : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs)
    (k : ℕ) (hk : k < bs.length)
    (hmax : ∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |bs[k].ctr 1|)
    (hsin : PeakSinOppositeAt bs[k])
    (hH : 0 ≤ H₀)
    (hH_in : ∀ (j : ℕ) (hj : j < bs.length), toll bs[j].inGate / 2 ≤ H₀)
    (hM : (bs[k].d.cost.rail true + bs[k].d.cost.rail false) / 2 ≤ M₀) :
    L < R ∧
    2 ≤ bs.length ∧
    bs.map BoundDisk.step = ss ∧
    (∀ (j : ℕ) (hj : j < bs.length), DiskInBox L R bs[j]) ∧
    2 * bs[k].r ≤ 2 * (R - L) + 4 * H₀ + M₀ ∧
    (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ bs[k].r) ∧
    (bs[0]'(by have := hs.two_le; omega)).r ≤ (R - L) + bs[k].r ∧
    (bs[bs.length - 1]'(by have := hs.two_le; omega)).r ≤ (R - L) + bs[k].r ∧
    (∀ (j : ℕ) (hj : j < bs.length),
      bs[j].r ≤ (R - L) + bs[k].r + H₀ ∧
      2 * bs[j].r ≤ 4 * (R - L) + 6 * H₀ + M₀) ∧
    (∀ (j : ℕ) (hj : j < bs.length),
      ∃ c_in c_out : ℝ,
        AxisCrossing bs[j].inGate c_in ∧ AxisCrossing bs[j].outGate c_out ∧
        L ≤ c_in ∧ c_in < c_out ∧ c_out ≤ R ∧
        (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = toll bs[j].inGate ∧
          bs[j].r ^ 2 = |c_in - bs[j].x| ^ 2 + |bs[j].ctr 1| ^ 2 + a * b ∧
          a * b ≤ (toll bs[j].inGate / 2) ^ 2 ∧
          bs[j].leftX ≤ c_in ∧ c_in ≤ bs[j].rightX) ∧
        (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = toll bs[j].outGate ∧
          bs[j].r ^ 2 = |c_out - bs[j].x| ^ 2 + |bs[j].ctr 1| ^ 2 + a * b ∧
          a * b ≤ (toll bs[j].outGate / 2) ^ 2 ∧
          bs[j].leftX ≤ c_out ∧ c_out ≤ bs[j].rightX)) := by
  have hlen2 := hs.two_le
  obtain ⟨hLR, hbox_mem⟩ := strictRunSync_in_box hs
  have hD_nn : 0 ≤ R - L := (sub_pos.mpr hLR).le
  have hall_tolls := strictRunSync_all_gate_tolls_le hs hH hH_in
  have hpeak : 2 * bs[k].r ≤ 2 * (R - L) + 4 * H₀ + M₀ :=
    strictRunSync_peak_radius_bound hs k hk (hall_tolls k hk).1 (hall_tolls k hk).2 hsin hM
  have hp_nn : 0 ≤ bs[k].r := bs[k].d.hr
  have hv_le : ∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ bs[k].r := fun j hj =>
    (hmax j hj).trans (abs_ctr_y_le_r bs[k])
  obtain ⟨_, hsteps, hin0, hlx0, _, hout_last, hrx_last, _, _, _⟩ := hs.geom_props
  have hfirst_tight : (bs[0]'(by omega)).r ≤ (R - L) + bs[k].r := by
    let b0 := bs[0]'(by omega)
    obtain ⟨_, _, c_in, _, hc1, _, _, _, _, hd1, _⟩ := strictRunSync_peak_dx_bounds hs 0 (by omega)
    have hcin_eq : c_in = b0.leftX := by
      have h1 : AxisCrossing (pole L) c_in := by rwa [← hin0]
      obtain ⟨t, _, _, heq⟩ := h1
      have hx := congrArg (fun p : P => p 0) heq
      simp only [along, pole, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0] at hx
      rw [hlx0]; linarith
    have hdx0 : |b0.leftX - b0.d.x| ≤ R - L := by rwa [← hcin_eq]
    exact diskData_radius_le_of_virtual_left b0.d hD_nn hp_nn hdx0 (hv_le 0 (by omega))
  have hlast_tight : (bs[bs.length - 1]'(by omega)).r ≤ (R - L) + bs[k].r := by
    let bn := bs[bs.length - 1]'(by omega)
    obtain ⟨_, _, _, c_out, _, hc2, _, _, _, _, hd2⟩ :=
      strictRunSync_peak_dx_bounds hs (bs.length - 1) (by omega)
    have hcout_eq : c_out = bn.rightX := by
      have h1 : AxisCrossing (pole R) c_out := by rwa [← hout_last]
      obtain ⟨t, _, _, heq⟩ := h1
      have hx := congrArg (fun p : P => p 0) heq
      simp only [along, pole, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0] at hx
      rw [hrx_last]; linarith
    have hdxn : |bn.rightX - bn.d.x| ≤ R - L := by rwa [← hcout_eq]
    exact diskData_radius_le_of_virtual_right bn.d hD_nn hp_nn hdxn (hv_le (bs.length - 1) (by omega))
  have hall_bound : ∀ (j : ℕ) (hj : j < bs.length),
      bs[j].r ≤ (R - L) + bs[k].r + H₀ ∧
      2 * bs[j].r ≤ 4 * (R - L) + 6 * H₀ + M₀ := by
    intro j hj
    obtain ⟨_, _, c_in, _, hc1, _, _, _, _, hd1, _⟩ := strictRunSync_peak_dx_bounds hs j hj
    exact diskData_radius_bound_of_start bs[j].d hD_nn hH hp_nn hpeak hc1 hd1 (hv_le j hj) (hH_in j hj)
  have hall_power : ∀ (j : ℕ) (hj : j < bs.length),
      ∃ c_in c_out : ℝ,
        AxisCrossing bs[j].inGate c_in ∧ AxisCrossing bs[j].outGate c_out ∧
        L ≤ c_in ∧ c_in < c_out ∧ c_out ≤ R ∧
        (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = toll bs[j].inGate ∧
          bs[j].r ^ 2 = |c_in - bs[j].x| ^ 2 + |bs[j].ctr 1| ^ 2 + a * b ∧
          a * b ≤ (toll bs[j].inGate / 2) ^ 2 ∧
          bs[j].leftX ≤ c_in ∧ c_in ≤ bs[j].rightX) ∧
        (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = toll bs[j].outGate ∧
          bs[j].r ^ 2 = |c_out - bs[j].x| ^ 2 + |bs[j].ctr 1| ^ 2 + a * b ∧
          a * b ≤ (toll bs[j].outGate / 2) ^ 2 ∧
          bs[j].leftX ≤ c_out ∧ c_out ≤ bs[j].rightX) := by
    intro j hj
    obtain ⟨_, _, c_in, c_out, hc1, hc2, hlo, hlt, hhi, _, _⟩ := strictRunSync_peak_dx_bounds hs j hj
    exact ⟨c_in, c_out, hc1, hc2, hlo, hlt, hhi,
      diskData_power_start bs[j].d hc1, diskData_power_stop bs[j].d hc2⟩
  exact ⟨hLR, hlen2, hsteps, fun j hj => hbox_mem bs[j] (List.getElem_mem hj),
    hpeak, hv_le, hfirst_tight, hlast_tight, hall_bound, hall_power⟩

/-- 全链半径总装定理（联合 `Lean15A.strictRunSync_peak_opposite_normals` 自动选取峰值下标 `k`）：
    显式保留峰值正弦符号接口 `hsin`，其余全部由 `StrictRunSync`、`PeakDisk.peak` 与 `Lean15C` 闭合。 -/
theorem strictRunSync_full_radius_bound {L R H₀ M₀ : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs)
    (hsin : ∀ (k : ℕ) (hk : k < bs.length),
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |bs[k].ctr 1|) →
      PeakSinOppositeAt bs[k])
    (hH : 0 ≤ H₀)
    (hH_in : ∀ (j : ℕ) (hj : j < bs.length), toll bs[j].inGate / 2 ≤ H₀)
    (hM : ∀ (j : ℕ) (hj : j < bs.length),
      (bs[j].d.cost.rail true + bs[j].d.cost.rail false) / 2 ≤ M₀) :
    ∃ (k : ℕ) (hk : k < bs.length),
      L < R ∧
      2 ≤ bs.length ∧
      bs.map BoundDisk.step = ss ∧
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |bs[k].ctr 1|) ∧
      2 * bs[k].r ≤ 2 * (R - L) + 4 * H₀ + M₀ ∧
      (bs[0]'(by have := hs.two_le; omega)).r ≤ (R - L) + bs[k].r ∧
      (bs[bs.length - 1]'(by have := hs.two_le; omega)).r ≤ (R - L) + bs[k].r ∧
      (∀ (j : ℕ) (hj : j < bs.length),
        bs[j].r ≤ (R - L) + bs[k].r + H₀ ∧
        2 * bs[j].r ≤ 4 * (R - L) + 6 * H₀ + M₀) := by
  obtain ⟨k, hk, _, _, _, _, _, _, _, hmax, _⟩ := strictRunSync_peak_opposite_normals hs
  obtain ⟨hLR, hlen2, hsteps, _, hpeak, _, hfirst, hlast, hall, _⟩ :=
    strictRunSync_full_radius_bound_at hs k hk hmax (hsin k hk hmax) hH hH_in (hM k hk)
  exact ⟨k, hk, hLR, hlen2, hsteps, hmax, hpeak, hfirst, hlast, hall⟩

/-- 直接面向 `StrictRun L ss R` 的全链半径总装定理（通过 `Lean15A.strictRunSync_of_strictRun` 同步绑定）。 -/
theorem strictRun_full_radius_bound {L R H₀ M₀ : ℝ} {ss : List Step}
    (h : StrictRun L ss R)
    (hH : 0 ≤ H₀)
    (hsin : ∀ (bs : List BoundDisk), StrictRunSync L ss R bs →
      ∀ (k : ℕ) (hk : k < bs.length),
        (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |bs[k].ctr 1|) →
        PeakSinOppositeAt bs[k])
    (hH_in : ∀ (bs : List BoundDisk), StrictRunSync L ss R bs →
      ∀ (j : ℕ) (hj : j < bs.length), toll bs[j].inGate / 2 ≤ H₀)
    (hM : ∀ (bs : List BoundDisk), StrictRunSync L ss R bs →
      ∀ (j : ℕ) (hj : j < bs.length),
        (bs[j].d.cost.rail true + bs[j].d.cost.rail false) / 2 ≤ M₀) :
    ∃ (bs : List BoundDisk) (_ : StrictRunSync L ss R bs) (k : ℕ) (hk : k < bs.length),
      bs.map BoundDisk.step = ss ∧
      2 * bs[k].r ≤ 2 * (R - L) + 4 * H₀ + M₀ ∧
      (∀ (j : ℕ) (hj : j < bs.length),
        bs[j].r ≤ (R - L) + bs[k].r + H₀ ∧
        2 * bs[j].r ≤ 4 * (R - L) + 6 * H₀ + M₀) := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  obtain ⟨k, hk, _, _, hsteps, _, hpeak, _, _, hall⟩ :=
    strictRunSync_full_radius_bound hs (hsin bs hs) hH (hH_in bs hs) (hM bs hs)
  exact ⟨bs, hs, k, hk, hsteps, hpeak, hall⟩

/-! ## 4. 由总平均轨长自动导出 `H₀` 与 `M₀`（消除显式 `H₀, M₀` 参数） -/

/-- 单盘两站点弦长不超过对应轨道弧长。 -/
theorem dist_le_rail {p q : Sites} (d : DiskData p q) (i : Bool) :
    dist (p i) (q i) ≤ d.cost.rail i := by
  rw [d.start i, d.stop i]
  exact chord_bound d.x d.r d.a (d.u i) (d.v i) i d.hr (d.order i)
    (by linarith [d.lo i, d.hi i, d.width i])

/-- 单盘轨道弧长非负。 -/
theorem rail_nonneg (b : BoundDisk) (i : Bool) : 0 ≤ b.d.cost.rail i :=
  mul_nonneg b.d.hr (sub_nonneg.mpr (b.d.order i))

/-- 单盘平均轨长 `(rail true + rail false) / 2`。 -/
def meanCost (b : BoundDisk) : ℝ :=
  (b.d.cost.rail true + b.d.cost.rail false) / 2

/-- 整条链的平均轨长总和。 -/
def chainMeanSum (bs : List BoundDisk) : ℝ :=
  (bs.map meanCost).sum

theorem meanCost_nonneg (b : BoundDisk) : 0 ≤ meanCost b :=
  div_nonneg (add_nonneg (rail_nonneg b true) (rail_nonneg b false)) (by norm_num)

theorem list_sum_nonneg_of_forall {α : Type*} (f : α → ℝ) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem chainMeanSum_nonneg (bs : List BoundDisk) : 0 ≤ chainMeanSum bs :=
  list_sum_nonneg_of_forall meanCost bs fun b _ => meanCost_nonneg b

theorem meanCost_le_chainMeanSum (bs : List BoundDisk) (j : ℕ) (hj : j < bs.length) :
    meanCost bs[j] ≤ chainMeanSum bs := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, chainMeanSum, List.map_cons, List.sum_cons]
      have hnn := chainMeanSum_nonneg bs
      dsimp only [chainMeanSum] at hnn
      linarith
    | succ j' =>
      simp only [List.getElem_cons_succ, chainMeanSum, List.map_cons, List.sum_cons]
      have hsub := ih j' (by simpa using hj)
      dsimp only [chainMeanSum] at hsub
      linarith [meanCost_nonneg b]

/-- 尾链上的三角不等式：任一盘入口门到右终端 `(R, 0)` 的距离不超过该盘及其后所有弧长之和，
    且从首盘入口门到任意盘入口门的距离不超过该盘之前所有弧长之和。 -/
private theorem strictTailSync_dist_bounds {x R : ℝ} {p : Sites} {ss : List Step}
    {bs : List BoundDisk} (ht : StrictTailSync x p ss R bs) (i : Bool) :
    ∀ (j : ℕ) (hj : j < bs.length),
      dist (p i) (bs[j].inGate i) ≤ ((bs.take j).map (fun b => b.d.cost.rail i)).sum ∧
      dist (bs[j].inGate i) (xy R 0) ≤ ((bs.drop j).map (fun b => b.d.cost.rail i)).sum := by
  induction ht with
  | @last x' p' q' d _ _ =>
    intro j hj
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0
    refine ⟨by simp, ?_⟩
    have hq : xy d.rightX 0 = pole d.rightX i := by cases i <;> rfl
    simp only [List.getElem_cons_zero, List.drop_zero, List.map_singleton, List.sum_singleton]
    rw [hq]
    exact dist_le_rail d.resetRight i
  | @next x' v p' q' ss' bs' d _ hq _ htail ih =>
    have hq0 : (bs'[0]'(by have := htail.nonempty; omega)).inGate = q' :=
      (htail.geom_props hq).2.1
    intro j hj
    cases j with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [List.getElem_cons_zero, List.drop_zero, List.map_cons, List.sum_cons]
      have htail0 := (ih 0 (by have := htail.nonempty; omega)).2
      rw [hq0] at htail0
      simp only [List.drop_zero] at htail0
      exact (dist_triangle (p' i) (q' i) (xy v 0)).trans
        (add_le_add (dist_le_rail d i) htail0)
    | succ j' =>
      have hj' : j' < bs'.length := by simpa using hj
      obtain ⟨hpre, hsuf⟩ := ih j' hj'
      refine ⟨?_, ?_⟩
      · simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
        exact (dist_triangle (p' i) (q' i) (bs'[j'].inGate i)).trans
          (add_le_add (dist_le_rail d i) hpre)
      · simp only [List.getElem_cons_succ, List.drop_succ_cons]
        exact hsuf

/-- `StrictRunSync` 上任意入口门满足 `toll bs[j].inGate / 2 ≤ chainMeanSum bs / 2`。 -/
theorem strictRunSync_toll_half_le_meanSum {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (j : ℕ) (hj : j < bs.length) :
    toll bs[j].inGate / 2 ≤ chainMeanSum bs / 2 := by
  have hsum_eq (xs : List BoundDisk) :
      (xs.map (fun b => b.d.cost.rail true)).sum +
      (xs.map (fun b => b.d.cost.rail false)).sum = 2 * chainMeanSum xs := by
    induction xs with
    | nil => simp [chainMeanSum]
    | cons b xs ih =>
      simp only [chainMeanSum, List.map_cons, List.sum_cons, meanCost] at ih ⊢
      linarith
  have hsplit (xs : List BoundDisk) (n : ℕ) (i : Bool) :
      ((xs.take n).map (fun b => b.d.cost.rail i)).sum +
      ((xs.drop n).map (fun b => b.d.cost.rail i)).sum =
      (xs.map (fun b => b.d.cost.rail i)).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hpre_suf (i : Bool) :
      dist (xy L 0) (bs[j].inGate i) ≤ ((bs.take j).map (fun b => b.d.cost.rail i)).sum ∧
      dist (bs[j].inGate i) (xy R 0) ≤ ((bs.drop j).map (fun b => b.d.cost.rail i)).sum := by
    cases hs with
    | @first _ p q ss' bs' d hq _ htail =>
      have hq0 : (bs'[0]'(by have := htail.nonempty; omega)).inGate = q :=
        (htail.geom_props hq).2.1
      have hpL : xy d.leftX 0 = pole d.leftX i := by cases i <;> rfl
      cases j with
      | zero =>
        refine ⟨by simp [pole], ?_⟩
        simp only [List.getElem_cons_zero, List.drop_zero, List.map_cons, List.sum_cons]
        have htail0 := (strictTailSync_dist_bounds htail i 0 (by have := htail.nonempty; omega)).2
        rw [hq0] at htail0
        simp only [List.drop_zero] at htail0
        have hstep0 : dist (pole d.leftX i) (q i) ≤ d.resetLeft.cost.rail i :=
          dist_le_rail d.resetLeft i
        exact (dist_triangle (pole d.leftX i) (q i) (xy R 0)).trans (add_le_add hstep0 htail0)
      | succ j' =>
        have hj' : j' < bs'.length := by simpa using hj
        obtain ⟨hpre, hsuf⟩ := strictTailSync_dist_bounds htail i j' hj'
        refine ⟨?_, ?_⟩
        · simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
          rw [hpL]
          exact (dist_triangle (pole d.leftX i) (q i) (bs'[j'].inGate i)).trans
            (add_le_add (dist_le_rail d.resetLeft i) hpre)
        · simp only [List.getElem_cons_succ, List.drop_succ_cons]
          exact hsuf
  have h1 : toll bs[j].inGate ≤
      dist (xy L 0) (bs[j].inGate true) + dist (xy L 0) (bs[j].inGate false) := by
    unfold toll
    calc dist (bs[j].inGate true) (bs[j].inGate false)
        ≤ dist (bs[j].inGate true) (xy L 0) + dist (xy L 0) (bs[j].inGate false) :=
          dist_triangle _ _ _
      _ = dist (xy L 0) (bs[j].inGate true) + dist (xy L 0) (bs[j].inGate false) := by
          rw [dist_comm (bs[j].inGate true) (xy L 0)]
  have h2 : toll bs[j].inGate ≤
      dist (bs[j].inGate true) (xy R 0) + dist (bs[j].inGate false) (xy R 0) := by
    unfold toll
    calc dist (bs[j].inGate true) (bs[j].inGate false)
        ≤ dist (bs[j].inGate true) (xy R 0) + dist (xy R 0) (bs[j].inGate false) :=
          dist_triangle _ _ _
      _ = dist (bs[j].inGate true) (xy R 0) + dist (bs[j].inGate false) (xy R 0) := by
          rw [dist_comm (xy R 0) (bs[j].inGate false)]
  have hpreT := (hpre_suf true).1
  have hsufT := (hpre_suf true).2
  have hpreF := (hpre_suf false).1
  have hsufF := (hpre_suf false).2
  have hsumT := hsplit bs j true
  have hsumF := hsplit bs j false
  have htot := hsum_eq bs
  linarith

/-- 仅依赖 `PeakSinOppositeAt` 的全链半径界：用 `chainMeanSum bs` 自动给出
    `H₀ = chainMeanSum bs / 2` 与 `M₀ = chainMeanSum bs`，从而得出
    峰值界 `2 * pk.r ≤ 2 * (R - L) + 3 * chainMeanSum bs` 与
    全链界 `2 * b.r ≤ 4 * (R - L) + 4 * chainMeanSum bs`。 -/
theorem strictRunSync_radius_bound_of_meanSum {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs)
    (hsin : ∀ (k : ℕ) (hk : k < bs.length),
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |bs[k].ctr 1|) →
      PeakSinOppositeAt bs[k]) :
    ∃ (k : ℕ) (hk : k < bs.length),
      2 * bs[k].r ≤ 2 * (R - L) + 3 * chainMeanSum bs ∧
      (∀ (j : ℕ) (hj : j < bs.length),
        bs[j].r ≤ (R - L) + bs[k].r + chainMeanSum bs / 2 ∧
        2 * bs[j].r ≤ 4 * (R - L) + 4 * chainMeanSum bs) := by
  have hH : 0 ≤ chainMeanSum bs / 2 := div_nonneg (chainMeanSum_nonneg bs) (by norm_num)
  obtain ⟨k, hk, _, _, _, _, hpeak, _, _, hall⟩ :=
    strictRunSync_full_radius_bound hs hsin hH
      (fun j hj => strictRunSync_toll_half_le_meanSum hs j hj)
      (fun j hj => meanCost_le_chainMeanSum bs j hj)
  refine ⟨k, hk, by linarith, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hall j hj
  exact ⟨h1, by linarith⟩

/-! ## 5. 负测试：缺少峰值正弦异号条件 `PeakSinOppositeAt` 时峰值界不成立 -/

/-- 反例：对任意 `r = 10` 的圆盘，取极小的相同正法向角（`φ_in = φ_out = 0`? 取 `φ_in = φ_out > 0`），
    可使 `sin (phiIn d) * sin (phiOut d) > 0`、`2 * D + 4 * H₀ + M₀ < 2 * d.r`。 -/
theorem counterexample_peak_bound_without_sin_opp :
    ∃ (p q : Sites) (d : DiskData p q) (D H₀ M₀ c e : ℝ),
      AxisCrossing p c ∧ AxisCrossing q e ∧
      |c - d.x| ≤ D ∧ |e - d.x| ≤ D ∧
      toll p / 2 ≤ H₀ ∧ toll q / 2 ≤ H₀ ∧
      (d.cost.rail true + d.cost.rail false) / 2 ≤ M₀ ∧
      0 < sin (phiIn d) * sin (phiOut d) ∧
      2 * D + 4 * H₀ + M₀ < 2 * d.r := by
  -- 圆盘：r = 10, a = π/2, x = 0, u = v = (-π/3, π/3)
  -- phiIn = phiOut = π/3 > 0, halfIn = halfOut = π/2 > 0
  -- 等等：u = (-π/3, π/3) 时 cos(u_true) = cos(u_false) = 1/2，两门重合，M = 0，
  -- 但 halfIn = π/2 会导致 toll = 2r；改取 u = v = (-π/2 + 1/10, π/2 - 1/10) 则
  -- phiIn = phiOut = π/2 - 1/10, halfIn = halfOut = 1/2？不对：
  -- u true = -π/2 + 1/10, u false = π/2 - 1/10 ⇒ u true + u false = 0 ⇒ half = π/2。
  -- 应取 u true = π/2 - 1/10, u false = -π/2 + 1/10？需 u ∈ [-π/2, π/2]。
  -- 要使 half 小且 phi 大，取 a = π/2，u true = π/2 - 1/10, u false = π/2 - 1/10（不，需 u_false 负）：
  -- Wait: halfIn = (π - u true - u false)/2, phiIn = (u false - u true)/2.
  -- 令 u true = 0, u false = π - 1/5（注意 a = π/2 时 radian false = π/2，不够！）。
  -- 取 a = 1/2：radian true = 1/2, radian false = π - 1/2！
  -- 令 u true = v true = 1/2 - 1/10 = 2/5, u false = v false = π - 1/2 - 1/10 = π - 3/5！
  -- 则：half = (π - (2/5) - (π - 3/5))/2 = 1/10，sin(half) = sin(1/10) < 1/10，
  --     toll/2 = r * sin(1/10) < 10 * (1/10) = 1！
  --     phi = ((π - 3/5) - 2/5)/2 = (π - 1)/2 ∈ (0, π/2)，sin(phi) > 0！
  --     M = 0！
  --     cx = ex = r * cos(half) * cos(phi) ≤ 10 * sin(1/2) < 10 * (1/2) = 5！
  --     等等：2*D + 4*H₀ + M₀ < 2*5 + 4*1 + 0 = 14 < 20 = 2*r！
  let a : ℝ := 1 / 2
  let δ : ℝ := 1 / 10
  let u : Pair := fun i => if i then a - δ else π - a - δ
  have hpi : 3 < π := Real.pi_gt_three
  have hpi4 : π < 4 := Real.pi_lt_four
  have ha0 : 0 ≤ a := by norm_num [a]
  have hab : a ≤ π := by dsimp [a]; linarith
  have hlo : ∀ i, -radian a i ≤ u i := by
    intro i; cases i <;> simp [radian, u, a, δ] <;> linarith
  have hhi : ∀ i, u i ≤ radian a i := by
    intro i; cases i <;> simp [radian, u, a, δ]
  let p : Sites := fun i => xyArc 0 10 a i (u i)
  let d : DiskData p p := {
    x := 0
    r := 10
    a := a
    hr := by norm_num
    ha := ha0
    bound := hab
    u := u
    v := u
    lo := hlo
    order := fun _ => le_rfl
    hi := hhi
    start := fun _ => rfl
    stop := fun _ => rfl
  }
  have hphi : phiIn d = (π - 1) / 2 := by
    simp [phiIn, d, u, a, δ]; ring
  have hphi_eq : phiOut d = phiIn d := rfl
  have hhalf : halfIn d = δ := by
    simp [halfIn, d, u, a, δ]; ring
  have hsin_phi_pos : 0 < sin (phiIn d) := by
    rw [hphi]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_phi_lt : cos (phiIn d) = sin (1 / 2) := by
    rw [hphi, show (π - 1) / 2 = π / 2 - 1 / 2 by ring, cos_pi_div_two_sub]
  have hcost0 : (d.cost.rail true + d.cost.rail false) / 2 = 0 := by
    simp [DiskData.cost, d]
  have htoll_eq : toll p / 2 = 10 * sin δ := by
    have h1 := half_toll_start d
    rw [hhalf] at h1
    exact h1
  have hsin_d_le : sin δ ≤ δ := sin_le (by norm_num [δ])
  have hH_bd : toll p / 2 ≤ 1 := by
    rw [htoll_eq]
    dsimp [δ] at hsin_d_le ⊢
    linarith
  have hmid_x : gateMid p 0 = 10 * cos δ * cos (phiIn d) := by
    have h := gateMid_start_eq d
    have h0 := congrArg (fun pt : P => pt 0) h
    simp only [DiskData.ctr, normalOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0, d] at h0
    rw [hhalf] at h0
    linarith
  have hcos_d_nn : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by norm_num [δ]; linarith, by norm_num [δ]; linarith⟩
  have hcos_d_le : cos δ ≤ 1 := cos_le_one δ
  have hsin_half_nn : 0 ≤ sin (1 / 2) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hsin_half_le : sin (1 / 2) ≤ 1 / 2 := sin_le (by norm_num)
  have hmid_bd : |gateMid p 0| ≤ 5 := by
    rw [hmid_x, hcos_phi_lt, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcos_d_nn) hsin_half_nn)]
    nlinarith
  obtain ⟨c, hc⟩ := diskData_axisCrossing_start d
  have hcx_le : |c - d.x| ≤ 6 := by
    obtain ⟨t, ht0, ht1, heq⟩ := hc
    have h0 := congrArg (fun pt : P => pt 0) heq
    simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xy0] at h0
    have hcoord : |p true 0 - p false 0| ≤ toll p := by
      apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
      rw [sq_abs, dist_eq_norm, norm2]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (p true 1 - p false 1)]
    have he : gateMid p 0 - c = (t - 1 / 2) * (p true 0 - p false 0) := by
      simp only [gateMid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith
    have hdiff : |c - gateMid p 0| ≤ toll p / 2 := by
      rw [abs_sub_comm, he, abs_mul]
      have kt : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [mul_le_mul_of_nonneg_right kt (abs_nonneg (p true 0 - p false 0))]
    have hdx0 : d.x = 0 := rfl
    rw [hdx0, sub_zero, show c = gateMid p 0 + (c - gateMid p 0) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨p, p, d, 6, 1, 0, c, c, hc, hc, hcx_le, hcx_le, hH_bd, hH_bd,
    by linarith, ?_, ?_⟩
  · rw [hphi_eq]; exact mul_pos hsin_phi_pos hsin_phi_pos
  · change 2 * 6 + 4 * 1 + 0 < 2 * 10
    norm_num

#print axioms abs_ctr_y_le_r
#print axioms strictTailSync_in_box
#print axioms strictRunSync_in_box
#print axioms strictRunSync_peak_dx_bounds
#print axioms strictRunSync_all_gate_tolls_le
#print axioms strictRunSync_peak_radius_bound
#print axioms strictRunSync_full_radius_bound_at
#print axioms strictRunSync_full_radius_bound
#print axioms strictRun_full_radius_bound
#print axioms dist_le_rail
#print axioms strictRunSync_toll_half_le_meanSum
#print axioms strictRunSync_radius_bound_of_meanSum
#print axioms counterexample_peak_bound_without_sin_opp

end
end DT.Lean16B
