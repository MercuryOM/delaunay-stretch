import Lean15A
import Lean15D
import PeakDisk

/-!
# Lean16A：上界峰值——`StrictRunSync` 实际峰值圆的 `sin(phiIn) * sin(phiOut) ≤ 0`

本模块联合 `Lean15A`、`Lean15D` 与 `PeakDisk`，在独立命名空间 `DT.Lean16A` 下证明：
对于任意同步严格链 `hs : StrictRunSync L ss R bs`（以及经 `strictRunSync_of_strictRun`
从任意 `StrictRun L ss R` 导出的同步链），其实际峰值圆 `pk := bs[k]`（同时满足
`ss[k] = pk.d.cost` 与 `∀ j < bs.length, |bs[j].ctr 1| ≤ |pk.ctr 1|`）严格满足：

  `sin (phiIn pk.d) * sin (phiOut pk.d) ≤ 0`

证明完全由以下几何事实推出，**不**直接假设任何角符号：
1. **内部共享门**（`0 < k` 或 `k + 1 < bs.length`）：由 `Lean15D.gateMid_stop_eq`、
   `Lean15D.gateMid_start_eq` 与 `Lean15D.gate_seam_match` 得到相邻圆心差向量的极坐标公式
   `d₂.ctr - d₁.ctr = (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) • normalOf φ`
   （`φ = phiOut d₁ = phiIn d₂`），结合横坐标严格序 `d₁.x < d₂.x` 及 `SplitGate` 角域
   `|φ| < π / 2`（`cos φ > 0`），推出前向单位圆心差等于 `normalOf φ`；
2. **首尾虚拟门**（`k = 0` 或 `k + 1 = bs.length`）：由 `StrictRunSync.first` 的 `resetLeft`
   与 `StrictTailSync.last` 的 `resetRight` 构造子，结合 `Lean15D.virtual_left_angles` /
   `virtual_right_angles` 与 `Lean15A.virtual_left_vec` / `virtual_right_vec`，直接推出
   `d.ctr - xy L 0 = d.r • normalOf (phiIn d)` 与 `xy R 0 - d.ctr = d.r • normalOf (phiOut d)`，
   结合 `0 < d.r` 与 `|φ| < π / 2` 得到前向单位圆心差等于 `normalOf (phiIn d)` / `normalOf (phiOut d)`；
3. **峰值异号**：调用 `Lean15A.strictRunSync_peak_opposite_normals` 得到
   `n_in 1 * n_out 1 ≤ 0` 及按 `pk.ctr 1` 符号的细分，代入 `n_in = normalOf (phiIn pk.d)` 与
   `n_out = normalOf (phiOut pk.d)`，直接得出 `sin (phiIn pk.d) * sin (phiOut pk.d) ≤ 0`
   （且在 `0 < pk.r` 下 `phiIn, phiOut ∈ (-π/2, π/2)`、`cos > 0`）；
4. **对接 `PeakDisk.peak`**：作为条件接口推论，给定峰值盘两门轴交点 `AxisCrossing` 及
   `D, H, M` 界时，直接放电 `PeakDisk.peak` 的 `opp` 前提得出 `2 * pk.r ≤ 2 * D + 4 * H + M`；
5. **负测试反例**：显式构造非退化单圆盘（满足 `SplitGate p, SplitGate q`），其
   `sin (phiIn d) * sin (phiOut d) > 0`，验证 `opp` 并非任意圆盘的自动性质，而确系峰值条件所推。
-/

namespace DT.Lean16A

open Real
open scoped RealInnerProductSpace
open DT.Ladder
open DT.Ladder.Lean15A
open DT.Lean15D
open DT.PeakDisk

noncomputable section

/-! ## 1. 单位法向与相邻圆心差极坐标引理 -/

theorem norm_normalOf (φ : ℝ) : ‖normalOf φ‖ = 1 := by
  have hsq : ‖normalOf φ‖ ^ 2 = 1 := by
    rw [norm2]
    simp only [normalOf, xy0, xy1]
    nlinarith [cos_sq_add_sin_sq φ]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using hsq)

theorem unitVec_smul_normalOf {s φ : ℝ} (hs : 0 < s) :
    unitVec (s • normalOf φ) = normalOf φ := by
  unfold unitVec
  rw [norm_smul, Real.norm_of_nonneg hs.le, norm_normalOf, mul_one,
    smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- 由相邻共享 `SplitGate q` 的圆盘极坐标中点公式与横坐标严格序 `d₁.x < d₂.x`，
    推出圆心差向量沿共享门单位前向法向 `normalOf φ` 严格为正倍数。 -/
theorem center_diff_eq_smul_normalOf {p q z : Sites} (d₁ : DiskData p q) (d₂ : DiskData q z)
    (hq : SplitGate q) (hx : d₁.x < d₂.x) :
    phiOut d₁ = phiIn d₂ ∧
    -(π / 2) < phiOut d₁ ∧ phiOut d₁ < π / 2 ∧
    0 < d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂) ∧
    d₂.ctr - d₁.ctr =
      (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) • normalOf (phiOut d₁) ∧
    unitVec (d₂.ctr - d₁.ctr) = normalOf (phiOut d₁) ∧
    unitVec (d₂.ctr - d₁.ctr) = normalOf (phiIn d₂) := by
  have hseam := gate_seam_match true d₁ d₂ hq hx
  have hφ_eq : phiOut d₁ = phiIn d₂ := hseam.2.2.1
  have b1 := split_stop_angle_bounds d₁ hq true
  have hφ_lo : -(π / 2) < phiOut d₁ := b1.2.2.2.2.2.2.2.1
  have hφ_hi : phiOut d₁ < π / 2 := b1.2.2.2.2.2.2.2.2.1
  have hcos_pos : 0 < cos (phiOut d₁) := cos_pos_of_mem_Ioo ⟨hφ_lo, hφ_hi⟩
  have hdx : (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) * cos (phiOut d₁) =
      d₂.x - d₁.x := by
    have h := hseam.2.2.2.2.2.1
    unfold gOut at h
    rwa [cos_signVal_mul] at h
  have hs_pos : 0 < d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂) := by
    nlinarith
  have hm1 := gateMid_stop_eq d₁
  have hm2 := gateMid_start_eq d₂
  rw [← hφ_eq] at hm2
  have hdiff : d₂.ctr - d₁.ctr =
      (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) • normalOf (phiOut d₁) := by
    have heq : d₂.ctr + (d₂.r * cos (halfIn d₂)) • normalOf (phiOut d₁) =
        d₁.ctr + (d₁.r * cos (halfOut d₁)) • normalOf (phiOut d₁) := hm2.symm.trans hm1
    apply PiLp.ext; intro i
    have hi := congrArg (fun v : P => v i) heq
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hunit_out : unitVec (d₂.ctr - d₁.ctr) = normalOf (phiOut d₁) := by
    rw [hdiff]
    exact unitVec_smul_normalOf hs_pos
  have hunit_in : unitVec (d₂.ctr - d₁.ctr) = normalOf (phiIn d₂) := by
    rwa [← hφ_eq]
  exact ⟨hφ_eq, hφ_lo, hφ_hi, hs_pos, hdiff, hunit_out, hunit_in⟩

/-- 带显式门等式 `hsh : q₁ = q₂` 的相邻圆盘前向法向等式（避免调用点处理 `▸` 传输）。 -/
theorem center_diff_eq_smul_normalOf_eq {p q₁ q₂ z : Sites}
    (d₁ : DiskData p q₁) (d₂ : DiskData q₂ z) (hsh : q₁ = q₂)
    (hq : SplitGate q₁) (hx : d₁.x < d₂.x) :
    phiOut d₁ = phiIn d₂ ∧
    -(π / 2) < phiOut d₁ ∧ phiOut d₁ < π / 2 ∧
    0 < d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂) ∧
    d₂.ctr - d₁.ctr =
      (d₁.r * cos (halfOut d₁) - d₂.r * cos (halfIn d₂)) • normalOf (phiOut d₁) ∧
    unitVec (d₂.ctr - d₁.ctr) = normalOf (phiOut d₁) ∧
    unitVec (d₂.ctr - d₁.ctr) = normalOf (phiIn d₂) := by
  subst hsh
  exact center_diff_eq_smul_normalOf d₁ d₂ hq hx

/-- 左虚拟门（`d.resetLeft`）圆心差极坐标公式与单位前向法向等式。 -/
theorem virtual_left_unitVec_eq_normalOf {p q : Sites} (d : DiskData p q)
    (hq : SplitGate q) :
    -(π / 2) < phiIn d.resetLeft ∧ phiIn d.resetLeft < π / 2 ∧
    d.resetLeft.ctr - xy d.resetLeft.leftX 0 = d.resetLeft.r • normalOf (phiIn d.resetLeft) ∧
    unitVec (d.resetLeft.ctr - xy d.resetLeft.leftX 0) = normalOf (phiIn d.resetLeft) := by
  have hv := virtual_left_angles d hq true
  let d0 := d.resetLeft
  have hr : 0 < d0.r := hv.1
  have hφ : phiIn d0 = d.a - π / 2 := hv.2.2.2.2.1
  have hφ_lo : -(π / 2) < phiIn d0 := hv.2.2.2.2.2.1
  have hφ_hi : phiIn d0 < π / 2 := hv.2.2.2.2.2.2.1
  have hnorm_eq : normalOf (phiIn d0) = xy (sin d0.a) (-cos d0.a) := by
    unfold normalOf
    rw [hφ, cos_sub_pi_div_two, sin_sub_pi_div_two]
    rfl
  have hvec : d0.ctr - xy d0.leftX 0 = d0.r • normalOf (phiIn d0) := by
    rw [hnorm_eq, virtual_left_vec d0]
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [PiLp.smul_apply, smul_eq_mul]
  have hunit : unitVec (d0.ctr - xy d0.leftX 0) = normalOf (phiIn d0) := by
    rw [hvec]
    exact unitVec_smul_normalOf hr
  exact ⟨hφ_lo, hφ_hi, hvec, hunit⟩

/-- 右虚拟门（`d.resetRight`）圆心差极坐标公式与单位前向法向等式。 -/
theorem virtual_right_unitVec_eq_normalOf {p q : Sites} (d : DiskData p q)
    (hp : SplitGate p) :
    -(π / 2) < phiOut d.resetRight ∧ phiOut d.resetRight < π / 2 ∧
    xy d.resetRight.rightX 0 - d.resetRight.ctr = d.resetRight.r • normalOf (phiOut d.resetRight) ∧
    unitVec (xy d.resetRight.rightX 0 - d.resetRight.ctr) = normalOf (phiOut d.resetRight) := by
  have hv := virtual_right_angles d hp true
  let dN := d.resetRight
  have hr : 0 < dN.r := hv.1
  have hφ : phiOut dN = π / 2 - d.a := hv.2.2.2.2.1
  have hφ_lo : -(π / 2) < phiOut dN := hv.2.2.2.2.2.1
  have hφ_hi : phiOut dN < π / 2 := hv.2.2.2.2.2.2.1
  have hnorm_eq : normalOf (phiOut dN) = xy (sin dN.a) (cos dN.a) := by
    unfold normalOf
    rw [hφ, cos_pi_div_two_sub, sin_pi_div_two_sub]
    rfl
  have hvec : xy dN.rightX 0 - dN.ctr = dN.r • normalOf (phiOut dN) := by
    rw [hnorm_eq, virtual_right_vec dN]
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [PiLp.smul_apply, smul_eq_mul]
  have hunit : unitVec (xy dN.rightX 0 - dN.ctr) = normalOf (phiOut dN) := by
    rw [hvec]
    exact unitVec_smul_normalOf hr
  exact ⟨hφ_lo, hφ_hi, hvec, hunit⟩

/-! ## 2. 同步链首尾虚拟门结构引理与逐盘前向法向等式 -/

/-- `StrictTailSync` 的末盘确为 `resetRight`（左门为 `SplitGate`，右门为 `pole R`）。 -/
theorem strictTailSync_last_is_resetRight {x R : ℝ} {p : Sites} {ss : List Step}
    {bs : List BoundDisk} (hp : SplitGate p) (ht : StrictTailSync x p ss R bs) :
    ∃ (p₀ q₀ : Sites) (d₀ : DiskData p₀ q₀),
      SplitGate p₀ ∧
      bs[bs.length - 1]'(by have := ht.nonempty; omega) = ⟨p₀, pole d₀.rightX, d₀.resetRight⟩ ∧
      d₀.rightX = R := by
  induction ht with
  | last d _ _ =>
    exact ⟨_, _, d, hp, rfl, rfl⟩
  | @next _ _ p' q' _ bs' d _ hq _ htail ih =>
    obtain ⟨p₀, q₀, d₀, hp₀, hlast, hrx⟩ := ih hq
    have hlen : 1 ≤ bs'.length := htail.nonempty
    let b0 : BoundDisk := ⟨p', q', d⟩
    have hlast_eq : (b0 :: bs')[(b0 :: bs').length - 1]'(by simp) =
        bs'[bs'.length - 1]'(by omega) := by
      cases bs' with
      | nil => simp at hlen
      | cons b bs'' => simp
    refine ⟨p₀, q₀, d₀, hp₀, ?_, hrx⟩
    rw [hlast_eq]
    exact hlast

/-- `StrictRunSync` 的首盘确为 `resetLeft`（左门为 `pole L`，右门为 `SplitGate`）。 -/
theorem strictRunSync_first_is_resetLeft {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∃ (p₀ q₀ : Sites) (d₀ : DiskData p₀ q₀),
      SplitGate q₀ ∧
      bs[0]'(by have := hs.two_le; omega) = ⟨pole d₀.leftX, q₀, d₀.resetLeft⟩ ∧
      d₀.leftX = L := by
  cases hs with
  | first d hq _ _ =>
    exact ⟨_, _, d, hq, rfl, rfl⟩

/-- `StrictRunSync` 的末盘确为 `resetRight`（左门为 `SplitGate`，右门为 `pole R`）。 -/
theorem strictRunSync_last_is_resetRight {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∃ (p₀ q₀ : Sites) (d₀ : DiskData p₀ q₀),
      SplitGate p₀ ∧
      bs[bs.length - 1]'(by have := hs.two_le; omega) = ⟨p₀, pole d₀.rightX, d₀.resetRight⟩ ∧
      d₀.rightX = R := by
  cases hs with
  | @first _ p' q' _ bs' d hq _ ht =>
    obtain ⟨p₀, q₀, d₀, hp₀, hlast, hrx⟩ := strictTailSync_last_is_resetRight hq ht
    have hlen : 1 ≤ bs'.length := ht.nonempty
    let b0 : BoundDisk := ⟨pole d.leftX, q', d.resetLeft⟩
    have hlast_eq : (b0 :: bs')[(b0 :: bs').length - 1]'(by simp) =
        bs'[bs'.length - 1]'(by omega) := by
      cases bs' with
      | nil => simp at hlen
      | cons b bs'' => simp
    refine ⟨p₀, q₀, d₀, hp₀, ?_, hrx⟩
    rw [hlast_eq]
    exact hlast

/-- 对 `StrictRunSync` 中的**任意**圆盘 `bs[j]`，其入口前向单位圆心差向量精确等于
    `normalOf (phiIn bs[j].d)`，且 `phiIn bs[j].d ∈ (-π/2, π/2)`。含 `j = 0` 左虚拟门。 -/
theorem strictRunSync_entry_unitVec_eq_normalOf {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (j : ℕ) (hj : j < bs.length) :
    -(π / 2) < phiIn bs[j].d ∧ phiIn bs[j].d < π / 2 ∧
    0 < cos (phiIn bs[j].d) ∧
    unitVec (bs[j].ctr - (if j = 0 then xy L 0 else bs[j - 1].ctr)) = normalOf (phiIn bs[j].d) ∧
    sin (phiIn bs[j].d) = unitVec (bs[j].ctr - (if j = 0 then xy L 0 else bs[j - 1].ctr)) 1 := by
  let prev := if j = 0 then xy L 0 else bs[j - 1].ctr
  change -(π / 2) < phiIn bs[j].d ∧ phiIn bs[j].d < π / 2 ∧
    0 < cos (phiIn bs[j].d) ∧
    unitVec (bs[j].ctr - prev) = normalOf (phiIn bs[j].d) ∧
    sin (phiIn bs[j].d) = unitVec (bs[j].ctr - prev) 1
  by_cases h0 : j = 0
  · subst h0
    obtain ⟨p₀, q₀, d₀, hq₀, hb0, hlx⟩ := strictRunSync_first_is_resetLeft hs
    have hprev : prev = xy d₀.leftX 0 := by simp [prev, hlx]
    have hv := virtual_left_unitVec_eq_normalOf d₀ hq₀
    have hunit : unitVec (bs[0].ctr - prev) = normalOf (phiIn bs[0].d) := by
      rw [hprev]
      have hctr : bs[0].ctr = d₀.resetLeft.ctr := by
        simpa [BoundDisk.ctr] using congrArg BoundDisk.ctr hb0
      rw [hctr]
      have h := hv.2.2.2
      rw [hb0]
      exact h
    have hlo : -(π / 2) < phiIn bs[0].d := by rw [hb0]; exact hv.1
    have hhi : phiIn bs[0].d < π / 2 := by rw [hb0]; exact hv.2.1
    have hcos : 0 < cos (phiIn bs[0].d) := cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
    have hsin : sin (phiIn bs[0].d) = unitVec (bs[0].ctr - prev) 1 := by
      rw [hunit]; rfl
    exact ⟨hlo, hhi, hcos, hunit, hsin⟩
  · have hjm1 : (j - 1) + 1 < bs.length := by omega
    obtain ⟨_, _, _, _, _, _, _, _, hadj, _⟩ := hs.geom_props
    obtain ⟨hsh, hsp, hxlt, _, _, _⟩ := hadj (j - 1) hjm1
    have hidx : (j - 1) + 1 = j := by omega
    have hsh' : bs[j - 1].outGate = bs[j].inGate := by simpa [hidx] using hsh
    have hsp' : SplitGate bs[j].inGate := by rwa [← hsh']
    have hxlt' : bs[j - 1].x < bs[j].x := by simpa [hidx] using hxlt
    have hprev : prev = bs[j - 1].ctr := by simp [prev, h0]
    have hcd := center_diff_eq_smul_normalOf_eq bs[j - 1].d bs[j].d hsh' hsp hxlt'
    have hunit : unitVec (bs[j].ctr - prev) = normalOf (phiIn bs[j].d) := by
      rw [hprev]
      exact hcd.2.2.2.2.2.2
    have hlo : -(π / 2) < phiIn bs[j].d := by rw [← hcd.1]; exact hcd.2.1
    have hhi : phiIn bs[j].d < π / 2 := by rw [← hcd.1]; exact hcd.2.2.1
    have hcos : 0 < cos (phiIn bs[j].d) := cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
    have hsin : sin (phiIn bs[j].d) = unitVec (bs[j].ctr - prev) 1 := by
      rw [hunit]; rfl
    exact ⟨hlo, hhi, hcos, hunit, hsin⟩

/-- 对 `StrictRunSync` 中的**任意**圆盘 `bs[j]`，其出口前向单位圆心差向量精确等于
    `normalOf (phiOut bs[j].d)`，且 `phiOut bs[j].d ∈ (-π/2, π/2)`。含 `j + 1 = bs.length` 右虚拟门。 -/
theorem strictRunSync_exit_unitVec_eq_normalOf {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) (j : ℕ) (hj : j < bs.length) :
    -(π / 2) < phiOut bs[j].d ∧ phiOut bs[j].d < π / 2 ∧
    0 < cos (phiOut bs[j].d) ∧
    unitVec ((if _ : j + 1 = bs.length then xy R 0 else bs[j + 1].ctr) - bs[j].ctr) =
      normalOf (phiOut bs[j].d) ∧
    sin (phiOut bs[j].d) =
      unitVec ((if _ : j + 1 = bs.length then xy R 0 else bs[j + 1].ctr) - bs[j].ctr) 1 := by
  let next := if _ : j + 1 = bs.length then xy R 0 else bs[j + 1].ctr
  change -(π / 2) < phiOut bs[j].d ∧ phiOut bs[j].d < π / 2 ∧
    0 < cos (phiOut bs[j].d) ∧
    unitVec (next - bs[j].ctr) = normalOf (phiOut bs[j].d) ∧
    sin (phiOut bs[j].d) = unitVec (next - bs[j].ctr) 1
  by_cases hl : j + 1 = bs.length
  · have hidx : j = bs.length - 1 := by omega
    obtain ⟨p₀, q₀, d₀, hp₀, hlast, hrx⟩ := strictRunSync_last_is_resetRight hs
    have hbj : bs[j] = ⟨p₀, pole d₀.rightX, d₀.resetRight⟩ := by
      simpa [hidx] using hlast
    have hnext : next = xy d₀.rightX 0 := by simp [next, hl, hrx]
    have hv := virtual_right_unitVec_eq_normalOf d₀ hp₀
    have hunit : unitVec (next - bs[j].ctr) = normalOf (phiOut bs[j].d) := by
      rw [hnext]
      have hctr : bs[j].ctr = d₀.resetRight.ctr := by
        simpa [BoundDisk.ctr] using congrArg BoundDisk.ctr hbj
      rw [hctr, hbj]
      exact hv.2.2.2
    have hlo : -(π / 2) < phiOut bs[j].d := by rw [hbj]; exact hv.1
    have hhi : phiOut bs[j].d < π / 2 := by rw [hbj]; exact hv.2.1
    have hcos : 0 < cos (phiOut bs[j].d) := cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
    have hsin : sin (phiOut bs[j].d) = unitVec (next - bs[j].ctr) 1 := by
      rw [hunit]; rfl
    exact ⟨hlo, hhi, hcos, hunit, hsin⟩
  · have hjl : j + 1 < bs.length := by omega
    obtain ⟨_, _, _, _, _, _, _, _, hadj, _⟩ := hs.geom_props
    obtain ⟨hsh, hsp, hxlt, _, _, _⟩ := hadj j hjl
    have hnext : next = bs[j + 1].ctr := by simp [next, hl]
    have hcd := center_diff_eq_smul_normalOf_eq bs[j].d bs[j + 1].d hsh hsp hxlt
    have hunit : unitVec (next - bs[j].ctr) = normalOf (phiOut bs[j].d) := by
      rw [hnext]
      exact hcd.2.2.2.2.2.1
    have hlo : -(π / 2) < phiOut bs[j].d := hcd.2.1
    have hhi : phiOut bs[j].d < π / 2 := hcd.2.2.1
    have hcos : 0 < cos (phiOut bs[j].d) := cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
    have hsin : sin (phiOut bs[j].d) = unitVec (next - bs[j].ctr) 1 := by
      rw [hunit]; rfl
    exact ⟨hlo, hhi, hcos, hunit, hsin⟩

/-! ## 3. 主定理：`StrictRunSync` 实际峰值圆 `sin(phiIn) * sin(phiOut) ≤ 0` -/

/-- **A 组主定理（同步链形式）**：
    给定 `hs : StrictRunSync L ss R bs`，不重新量化 `bs`，直接给出真实峰值下标
    `k < bs.length`（同时定位 `bs[k]` 与 `ss[k]`），并由相邻圆心差与共享门的极坐标公式、
    首尾虚拟门公式以及横坐标严格序证明：
      `sin (phiIn bs[k].d) * sin (phiOut bs[k].d) ≤ 0`。 -/
theorem strictRunSync_peak_sin_mul_nonpos {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∃ (k : ℕ) (hk : k < bs.length),
      let pk := bs[k]
      let prev := if k = 0 then xy L 0 else bs[k - 1].ctr
      let next := if hl : k + 1 = bs.length then xy R 0 else bs[k + 1].ctr
      ss[k]'(by rw [← hs.length_eq]; exact hk) = pk.d.cost ∧
      0 < pk.r ∧ 0 < pk.a ∧ pk.a < π ∧
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |pk.ctr 1|) ∧
      -(π / 2) < phiIn pk.d ∧ phiIn pk.d < π / 2 ∧
      -(π / 2) < phiOut pk.d ∧ phiOut pk.d < π / 2 ∧
      0 < cos (phiIn pk.d) ∧ 0 < cos (phiOut pk.d) ∧
      unitVec (pk.ctr - prev) = normalOf (phiIn pk.d) ∧
      unitVec (next - pk.ctr) = normalOf (phiOut pk.d) ∧
      sin (phiIn pk.d) * sin (phiOut pk.d) ≤ 0 ∧
      (0 ≤ pk.ctr 1 → 0 ≤ sin (phiIn pk.d) ∧ sin (phiOut pk.d) ≤ 0) ∧
      (pk.ctr 1 ≤ 0 → sin (phiIn pk.d) ≤ 0 ∧ 0 ≤ sin (phiOut pk.d)) ∧
      (k = 0 → pk.inGate = pole L ∧ pk.leftX = L ∧ phiIn pk.d = pk.a - π / 2) ∧
      (k + 1 = bs.length → pk.outGate = pole R ∧ pk.rightX = R ∧ phiOut pk.d = π / 2 - pk.a) := by
  obtain ⟨k, hk, hstep, hr, ha, hapi, _, _, _, hmax, _, _, _, _, hmul, hpos_c, hneg_c,
    hleft, hright, _, _⟩ := strictRunSync_peak_opposite_normals hs
  obtain ⟨hilo, hihi, hicos, hiunit, hisin⟩ := strictRunSync_entry_unitVec_eq_normalOf hs k hk
  obtain ⟨holo, hohi, hocos, hounit, hosin⟩ := strictRunSync_exit_unitVec_eq_normalOf hs k hk
  refine ⟨k, hk, hstep, hr, ha, hapi, hmax, hilo, hihi, holo, hohi, hicos, hocos,
    hiunit, hounit, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hisin, hosin]; exact hmul
  · intro hnn
    rw [hisin, hosin]; exact hpos_c hnn
  · intro hnp
    rw [hisin, hosin]; exact hneg_c hnp
  · intro hk0
    obtain ⟨_, hgate, hlx, _⟩ := hleft hk0
    obtain ⟨p₀, q₀, d₀, hq₀, hb0, _⟩ := strictRunSync_first_is_resetLeft hs
    have hpk_eq : bs[k] = ⟨pole d₀.leftX, q₀, d₀.resetLeft⟩ := by simpa [hk0] using hb0
    have hφ : phiIn bs[k].d = bs[k].a - π / 2 := by
      rw [hpk_eq]
      exact (virtual_left_angles d₀ hq₀ true).2.2.2.2.1
    exact ⟨hgate, hlx, hφ⟩
  · intro hkl
    obtain ⟨_, hgate, hrx, _⟩ := hright hkl
    obtain ⟨p₀, q₀, d₀, hp₀, hlast, _⟩ := strictRunSync_last_is_resetRight hs
    have hidx : k = bs.length - 1 := by omega
    have hpk_eq : bs[k] = ⟨p₀, pole d₀.rightX, d₀.resetRight⟩ := by simpa [hidx] using hlast
    have hφ : phiOut bs[k].d = π / 2 - bs[k].a := by
      rw [hpk_eq]
      exact (virtual_right_angles d₀ hp₀ true).2.2.2.2.1
    exact ⟨hgate, hrx, hφ⟩

/-- **A 组主定理（`StrictRun` 入口形式）**：
    由 `StrictRun L ss R` 导出同步链 `bs`（`bs.map BoundDisk.step = ss`）与真实峰值圆 `bs[k]`，
    满足 `sin (phiIn bs[k].d) * sin (phiOut bs[k].d) ≤ 0`。 -/
theorem strictRun_peak_sin_mul_nonpos {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) :
    ∃ (bs : List BoundDisk) (hs : StrictRunSync L ss R bs) (k : ℕ) (hk : k < bs.length),
      bs.map BoundDisk.step = ss ∧
      ss[k]'(by rw [← hs.length_eq]; exact hk) = bs[k].d.cost ∧
      0 < bs[k].r ∧ 0 < bs[k].a ∧ bs[k].a < π ∧
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |bs[k].ctr 1|) ∧
      sin (phiIn bs[k].d) * sin (phiOut bs[k].d) ≤ 0 := by
  obtain ⟨bs, hs⟩ := strictRunSync_of_strictRun h
  obtain ⟨k, hk, hstep, hr, ha, hapi, hmax, _, _, _, _, _, _, _, _, hmul, _⟩ :=
    strictRunSync_peak_sin_mul_nonpos hs
  exact ⟨bs, hs, k, hk, hs.steps_eq, hstep, hr, ha, hapi, hmax, hmul⟩

/-! ## 4. 与 `DT.PeakDisk.peak` 的实际对接接口 -/

/-- **对接推论**：对任意 `StrictRunSync L ss R bs`，自动放电 `PeakDisk.peak` 的 `opp` 前提
    （`sin (phiIn) * sin (phiOut) ≤ 0`）。若外部（如 B 组）提供峰值盘两门轴交点及
    `D, H, M` 界，即可直接得出 `2 * bs[k].r ≤ 2 * D + 4 * H + M`。 -/
theorem strictRunSync_peak_with_peakDisk {L R : ℝ} {ss : List Step} {bs : List BoundDisk}
    (hs : StrictRunSync L ss R bs) :
    ∃ (k : ℕ) (hk : k < bs.length),
      ss[k]'(by rw [← hs.length_eq]; exact hk) = bs[k].d.cost ∧
      (∀ (j : ℕ) (hj : j < bs.length), |bs[j].ctr 1| ≤ |bs[k].ctr 1|) ∧
      sin (phiIn bs[k].d) * sin (phiOut bs[k].d) ≤ 0 ∧
      (∀ {D H M c e : ℝ},
        DT.Lean15C.AxisCrossing bs[k].inGate c →
        DT.Lean15C.AxisCrossing bs[k].outGate e →
        |c - bs[k].x| ≤ D →
        |e - bs[k].x| ≤ D →
        toll bs[k].inGate / 2 ≤ H →
        toll bs[k].outGate / 2 ≤ H →
        (bs[k].d.cost.rail true + bs[k].d.cost.rail false) / 2 ≤ M →
        2 * bs[k].r ≤ 2 * D + 4 * H + M) := by
  obtain ⟨k, hk, hstep, _, _, _, hmax, _, _, _, _, _, _, _, _, hmul, _⟩ :=
    strictRunSync_peak_sin_mul_nonpos hs
  refine ⟨k, hk, hstep, hmax, hmul, ?_⟩
  intro D H M c e hc he cx ex hp hq cost
  exact DT.PeakDisk.peak bs[k].d hc he cx ex hp hq hmul cost

/-! ## 5. 负测试与边界反例 -/

/-- 反例：非退化内门圆盘（满足 `SplitGate p` 与 `SplitGate q`）一般**不**满足
    `sin (phiIn d) * sin (phiOut d) ≤ 0`。说明该异号不等式确实依赖峰值条件与链结构。 -/
theorem counterexample_arbitrary_split_disk_sin_mul_pos :
    ∃ (p q : Sites) (d : DiskData p q),
      SplitGate p ∧ SplitGate q ∧
      0 < sin (phiIn d) * sin (phiOut d) := by
  -- 显式取 `x = 0, r = 1, a = π / 2`（圆心在轴上），
  -- `u = (-1/2, 1/4)`, `v = (-1/4, 1/2)`，检查：
  --   `-π/2 < u_t = -0.5 < v_t = -0.25 < π/2`
  --   `-π/2 < u_f = 0.25 < v_f = 0.5 < π/2`
  --   `phiIn  = (0.25 - (-0.5))/2 = 0.375 ∈ (0, π)`
  --   `phiOut = (0.5  - (-0.25))/2 = 0.375 ∈ (0, π)`
  -- 于是 `sin (phiIn) = sin (phiOut) = sin 0.375 > 0`!
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  let p : Sites := fun i => xyArc 0 1 (π / 2) i (if i then -(1 / 2) else 1 / 4)
  let q : Sites := fun i => xyArc 0 1 (π / 2) i (if i then -(1 / 4) else 1 / 2)
  let d : DiskData p q := {
    x := 0, r := 1, a := π / 2,
    hr := by norm_num,
    ha := by linarith,
    bound := by linarith,
    u := fun i => if i then -(1 / 2) else 1 / 4,
    v := fun i => if i then -(1 / 4) else 1 / 2,
    lo := fun i => by cases i <;> simp [radian] <;> linarith,
    order := fun i => by cases i <;> norm_num,
    hi := fun i => by cases i <;> simp [radian] <;> linarith,
    start := fun _ => rfl,
    stop := fun _ => rfl
  }
  have hp : SplitGate p := by
    constructor
    · change 0 < 1 * 1 * (cos (-(1 / 2 : ℝ)) - cos (π / 2))
      rw [cos_pi_div_two, sub_zero, one_mul, one_mul]
      exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · change -1 * 1 * (cos (1 / 4 : ℝ) - cos (π - π / 2)) < 0
      rw [show π - π / 2 = π / 2 by ring, cos_pi_div_two, sub_zero]
      have hc : 0 < cos (1 / 4 : ℝ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      linarith
  have hq : SplitGate q := by
    constructor
    · change 0 < 1 * 1 * (cos (-(1 / 4 : ℝ)) - cos (π / 2))
      rw [cos_pi_div_two, sub_zero, one_mul, one_mul]
      exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · change -1 * 1 * (cos (1 / 2 : ℝ) - cos (π - π / 2)) < 0
      rw [show π - π / 2 = π / 2 by ring, cos_pi_div_two, sub_zero]
      have hc : 0 < cos (1 / 2 : ℝ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      linarith
  have hphi_in : phiIn d = 3 / 8 := by unfold phiIn; dsimp [d]; norm_num
  have hphi_out : phiOut d = 3 / 8 := by unfold phiOut; dsimp [d]; norm_num
  have hsin_pos : 0 < sin (3 / 8 : ℝ) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  refine ⟨p, q, d, hp, hq, ?_⟩
  rw [hphi_in, hphi_out]
  exact mul_pos hsin_pos hsin_pos

/-- 实证非空测试：显式构造一条包含左、右虚拟门的 2 盘 `StrictRunSync`，
    验证主定理在真实 `StrictRunSync` 链上可实际实例化（无空前提）。 -/
theorem strictRunSync_two_disk_peak_instance :
    ∃ (L R : ℝ) (ss : List Step) (bs : List BoundDisk)
      (_ : StrictRunSync L ss R bs) (k : ℕ) (hk : k < bs.length),
      bs.length = 2 ∧
      sin (phiIn bs[k].d) * sin (phiOut bs[k].d) ≤ 0 ∧
      (k = 0 ∨ k = 1) := by
  -- 共享门 q = ((0, 1), (0, -1))；
  -- 盘 1：x₁ = 0, r₁ = 1, a₁ = π/2, 左虚拟门 resetLeft；
  -- 盘 2：x₂ = 1, r₂ = √2, a₂ = π/2, u₂ = -π/4, v₂ = π/2, 右虚拟门 resetRight。
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let q : Sites := fun i => xyArc 0 1 (π / 2) i 0
  let p_tmp : Sites := fun i => xyArc 0 1 (π / 2) i (-(1 / 4))
  let d₁ : DiskData p_tmp q := {
    x := 0, r := 1, a := π / 2,
    hr := by norm_num,
    ha := by linarith,
    bound := by linarith,
    u := fun _ => -(1 / 4),
    v := fun _ => 0,
    lo := fun i => by cases i <;> simp [radian] <;> linarith,
    order := fun _ => by norm_num,
    hi := fun i => by cases i <;> simp [radian] <;> linarith,
    start := fun _ => rfl,
    stop := fun _ => rfl
  }
  have hq : SplitGate q := by
    constructor
    · change 0 < 1 * 1 * (cos 0 - cos (π / 2))
      rw [cos_zero, cos_pi_div_two]; norm_num
    · change -1 * 1 * (cos 0 - cos (π - π / 2)) < 0
      rw [show π - π / 2 = π / 2 by ring, cos_zero, cos_pi_div_two]; norm_num
  have hq_atX : atX q = 0 := by
    unfold atX
    have h1 : (q true) 1 = 1 := by simp [q, xyArc, radian]
    have h2 : (q false) 1 = -1 := by simp [q, xyArc, radian, show π - π / 2 = π / 2 by ring]
    have h3 : (q true) 0 = 0 := by simp [q, xyArc]
    have h4 : (q false) 0 = 0 := by simp [q, xyArc]
    simp only [h1, h2, h3, h4]
    norm_num
  have hlx₁ : d₁.leftX < atX q := by
    rw [hq_atX]
    simp [DiskData.leftX, d₁]
  let d₂ : DiskData q (pole (1 + Real.sqrt 2)) := {
    x := 1, r := Real.sqrt 2, a := π / 2,
    hr := hsqrt2_pos.le,
    ha := by linarith,
    bound := by linarith,
    u := fun _ => -(π / 4),
    v := fun _ => π / 2,
    lo := fun i => by cases i <;> simp [radian] <;> linarith,
    order := fun _ => by linarith,
    hi := fun i => by cases i <;> simp [radian]; linarith,
    start := fun i => by
      have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      cases i
      · apply PiLp.ext; intro j; fin_cases j <;>
          simp [q, xyArc, radian, show π - π / 2 = π / 2 by ring, hsq]
      · apply PiLp.ext; intro j; fin_cases j <;>
          simp [q, xyArc, radian, hsq]
    stop := fun i => by
      cases i
      · apply PiLp.ext; intro j; fin_cases j <;>
          simp [pole, xyArc, radian, show π - π / 2 = π / 2 by ring]
      · apply PiLp.ext; intro j; fin_cases j <;>
          simp [pole, xyArc, radian]
  }
  have hrx₂ : atX q < d₂.rightX := by
    rw [hq_atX]
    simp [DiskData.rightX, d₂]
    linarith
  have ht : StrictTailSync d₁.x q [d₂.resetRight.cost] d₂.rightX
      [⟨q, pole d₂.rightX, d₂.resetRight⟩] :=
    StrictTailSync.last d₂ (by dsimp [d₁, d₂]; norm_num) hrx₂
  have hs : StrictRunSync d₁.leftX (d₁.resetLeft.cost :: [d₂.resetRight.cost]) d₂.rightX
      (⟨pole d₁.leftX, q, d₁.resetLeft⟩ :: [⟨q, pole d₂.rightX, d₂.resetRight⟩]) :=
    StrictRunSync.first d₁ hq hlx₁ ht
  obtain ⟨k, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, hmul, _⟩ :=
    strictRunSync_peak_sin_mul_nonpos hs
  exact ⟨d₁.leftX, d₂.rightX, _, _, hs, k, hk, rfl, hmul, by simp at hk; omega⟩

/-! ## 6. 公理审计 -/

#print axioms norm_normalOf
#print axioms unitVec_smul_normalOf
#print axioms center_diff_eq_smul_normalOf
#print axioms center_diff_eq_smul_normalOf_eq
#print axioms virtual_left_unitVec_eq_normalOf
#print axioms virtual_right_unitVec_eq_normalOf
#print axioms strictTailSync_last_is_resetRight
#print axioms strictRunSync_first_is_resetLeft
#print axioms strictRunSync_last_is_resetRight
#print axioms strictRunSync_entry_unitVec_eq_normalOf
#print axioms strictRunSync_exit_unitVec_eq_normalOf
#print axioms strictRunSync_peak_sin_mul_nonpos
#print axioms strictRun_peak_sin_mul_nonpos
#print axioms strictRunSync_peak_with_peakDisk
#print axioms counterexample_arbitrary_split_disk_sin_mul_pos
#print axioms strictRunSync_two_disk_peak_instance

end

end DT.Lean16A
