import Integrated

open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean20K
noncomputable section

/-!
# Lean20K：下界有限集采样构造（`T0` 模板与 `D.Core` 半中央圆对称采样）

本模块位于独立命名空间 `DT.Lean20K`，仅只读 `import Integrated`（不修改 `Integrated.lean`
或任何上游文件），零 `sorry`、零 `admit`、零 `native_decide`、零新增公理。

核心可调用引理：
1. **通用边界二进/单调有限集 + 非边界子集有限网构造 `SiteApprox`**：
   - `exists_finite_net_subset`：任意全有界集 `S ⊆ P` 存在完全落在 `S` 内部的有限 `ε`-网；
   - `exists_monotone_nets_subset`：任意紧集 `K` 的非边界子集 `K \ B` 存在单调递增的内部有限网序列；
   - `exists_siteApprox_of_boundary_finset`：由单调边界有限集序列 `Bfin` 与抗单调误差 `eB`
     合成 `A : SiteApprox K`，同时满足 `Antitone A.err`、`∀ n, Bfin n ⊆ A.sites n`
     与精确无表外点条件 `∀ n, ∀ z ∈ A.sites n, z ∈ B → z ∈ Bfin n`。
2. **任意紧 `T0 ⊇ arcTarget F l r apex` 的显式采样构造**：
   - `exists_siteApprox_of_arcTarget`：当 `l ≤ r` 且 `arcTarget F l r apex ⊆ T0` 时，
     用 `T0 \ arcTarget F l r apex` 的有限网与 `arcFinset F l r apex`（基于 `dyadicGrid`）
     构造 `A_T0 : SiteApprox T0`，同时满足 `A_T0.mono`、`Antitone A_T0.err`、`hT0_sub`、`hT0_onB`；
   - `arcFinset_zero_eq`：显式核验 `m = 0` 时 `arcFinset F l r apex 0 = {F.atAngle apex, F.atAngle l, F.atAngle r}`；
   - `exists_T0_siteApprox_for_realConfig`：直接对接 `DT.RealConfigJointData`。
3. **`D.Core` 半中央圆及双臂对称采样**：
   - 定义右半中央圆边界 `centralRightB X := insert zCorner (cArc X '' Icc 0 1)` 与
     右半二进有限集 `centralRightFinset F_c X d`；
   - 证明单调性、右半归属、包含于双臂 `arcFinset`、以及精确对称分解等式
     `centralRightFinset F_c X d ∪ (centralRightFinset F_c X d).image mirrorX = centralBilateralFinset F_c X d`；
   - `exists_core_siteApprox_general` / `exists_core_siteApprox_for_realConfig`：
     对任意单调趋于无穷的 `d_c`（含 `d_c n = n + 1` 与 `d_c n = n + 18`），
     构造 `A_core : SiteApprox D.Core` 同时满足 `Antitone A_core.err`、`hCore_sub`、`hCore_onB`；
   - `symmetric_core_siteApprox`：对称化后的 `A_core.sites n ∪ (A_core.sites n).image mirrorX`
     给出 `SiteApprox (D.Core ∪ mirrorX '' D.Core)` 且精确无双臂中央圆表外点。
4. **端到端对接 `DT.Lean13K.lower_without_initial_mesh`**：
   - `exists_template_siteApprox_for_lower`：一次性构造 `A_core`、`A_T0`、`depth`、`subdiv`、`minSub`、`d_c`
     （并保证 `∀ n, 18 ≤ d_c n`，自动覆盖 `cxt0ArcFinset D.X`）；
   - `lower_without_initial_mesh_of_compact_template`：直接调用 `DT.Lean13K.lower_without_initial_mesh`，
     消去全部 15 项采样与调度前提。
-/

/-! ## 第一部分：通用非边界有限网与 `SiteApprox` 构造器 -/

/-- 任意全有界集 `S ⊆ P` 对每个 `ε > 0` 都存在**完全落在 `S` 内部**的有限 `ε`-网。 -/
theorem exists_finite_net_subset {S : Set P} (hS : TotallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset P, (F : Set P) ⊆ S ∧ ∀ z ∈ S, ∃ y ∈ F, dist z y < ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hS (ε / 2) hhalf
  let t' : Set P := {c ∈ t | (Metric.ball c (ε / 2) ∩ S).Nonempty}
  have ht'_fin : t'.Finite := ht_fin.subset (fun _ hc => hc.1)
  choose pick hpick_ball hpick_S using fun c : t' => c.2.2
  have : Fintype t' := ht'_fin.fintype
  refine ⟨Finset.univ.image (fun c : t' => pick c), ?_, ?_⟩
  · intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hpick_S c
  · intro z hz
    obtain ⟨c, hc_t, hz_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
    let c' : t' := ⟨c, hc_t, ⟨z, hz_ball, hz⟩⟩
    refine ⟨pick c', Finset.mem_image.mpr ⟨c', Finset.mem_univ c', rfl⟩, ?_⟩
    have h1 : dist z c < ε / 2 := Metric.mem_ball.mp hz_ball
    have h2 : dist (pick c') c < ε / 2 := Metric.mem_ball.mp (hpick_ball c')
    calc
      dist z (pick c') ≤ dist z c + dist c (pick c') := dist_triangle z c (pick c')
      _ = dist z c + dist (pick c') c := by rw [dist_comm c (pick c')]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- 对紧集 `K` 的非边界子集 `K \ B` 与任意正误差序列 `ε`，
    存在单调递增的内部有限网序列 `net : ℕ → Finset P`。 -/
theorem exists_monotone_nets_subset {K B : Set P} (hK : IsCompact K)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ net : ℕ → Finset P,
      Monotone net ∧
      (∀ n, (net n : Set P) ⊆ K \ B) ∧
      (∀ n, ∀ z ∈ K \ B, ∃ y ∈ net n, dist z y ≤ ε n) := by
  have htb : TotallyBounded (K \ B) := hK.totallyBounded.subset Set.sdiff_subset
  choose raw hraw_sub hraw_cov using fun n => exists_finite_net_subset htb (hε n)
  let net : ℕ → Finset P := Nat.rec (raw 0) (fun n acc => acc ∪ raw (n + 1))
  have hraw_le : ∀ n, raw n ⊆ net n := by
    intro n
    cases n with
    | zero => exact Finset.Subset.refl _
    | succ m => exact Finset.subset_union_right
  have hstep : ∀ n, net n ⊆ net (n + 1) := fun _ => Finset.subset_union_left
  refine ⟨net, monotone_nat_of_le_succ hstep, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact hraw_sub 0
    | succ m ih =>
      intro y hy
      rw [Finset.mem_coe] at hy
      change y ∈ net m ∪ raw (m + 1) at hy
      rcases Finset.mem_union.mp hy with h1 | h2
      · exact ih (Finset.mem_coe.mpr h1)
      · exact hraw_sub (m + 1) (Finset.mem_coe.mpr h2)
  · intro n z hz
    obtain ⟨y, hy, hd⟩ := hraw_cov n z hz
    exact ⟨y, hraw_le n hy, hd.le⟩

/-- 通用拼装定理：给定紧集 `K` 及其子集 `B`，以及逼近 `B` 的单调有限集序列 `Bfin` 与抗单调误差 `eB`，
    用 `K \ B` 的内部单调二进有限网拼装出 `A : SiteApprox K`，精确满足：
    - `A.err n = max (eB n) ((1 / 2 : ℝ) ^ n)` 且 `Antitone A.err`；
    - `∀ n, Bfin n ⊆ A.sites n`；
    - `∀ n, ∀ z ∈ A.sites n, z ∈ B → z ∈ Bfin n`；
    - `A.mono : Monotone A.sites`。 -/
theorem exists_siteApprox_of_boundary_finset {K B : Set P} (hK : IsCompact K) (hBK : B ⊆ K)
    (Bfin : ℕ → Finset P) (eB : ℕ → ℝ)
    (heB_nonneg : ∀ n, 0 ≤ eB n)
    (heB_anti : Antitone eB)
    (heB_lim : Tendsto eB atTop (𝓝 0))
    (hBfin_sub : ∀ n, (Bfin n : Set P) ⊆ B)
    (hBfin_mono : Monotone Bfin)
    (hBfin_approx : ∀ n, ∀ z ∈ B, ∃ y ∈ Bfin n, dist z y ≤ eB n) :
    ∃ A : SiteApprox K,
      A.err = (fun n => max (eB n) ((1 / 2 : ℝ) ^ n)) ∧
      Antitone A.err ∧
      (∀ n, Bfin n ⊆ A.sites n) ∧
      (∀ n, ∀ z ∈ A.sites n, z ∈ B → z ∈ Bfin n) := by
  let ε : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  obtain ⟨net, hnet_mono, hnet_sub, hnet_cov⟩ :=
    exists_monotone_nets_subset (K := K) (B := B) hK ε hε_pos
  have hε_anti : Antitone ε := by
    intro m n hmn
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let A : SiteApprox K := {
    sites := fun n => Bfin n ∪ net n
    err := fun n => max (eB n) (ε n)
    err_nonneg := fun n => le_trans (heB_nonneg n) (le_max_left _ _)
    subset := by
      intro n z hz
      rw [Finset.mem_coe, Finset.mem_union] at hz
      rcases hz with h1 | h2
      · exact hBK (hBfin_sub n (Finset.mem_coe.mpr h1))
      · exact (hnet_sub n (Finset.mem_coe.mpr h2)).1
    mono := fun _ _ hmn => Finset.union_subset_union (hBfin_mono hmn) (hnet_mono hmn)
    approx := by
      intro n z hz
      by_cases hB : z ∈ B
      · obtain ⟨y, hy, hd⟩ := hBfin_approx n z hB
        exact ⟨y, Finset.mem_union_left _ hy, hd.trans (le_max_left _ _)⟩
      · obtain ⟨y, hy, hd⟩ := hnet_cov n z ⟨hz, hB⟩
        exact ⟨y, Finset.mem_union_right _ hy, hd.trans (le_max_right _ _)⟩
    tendsto_err := by
      simpa using heB_lim.max hε_lim
  }
  refine ⟨A, rfl, ?_, fun _ => Finset.subset_union_left, ?_⟩
  · intro m n hmn
    exact max_le_max (heB_anti hmn) (hε_anti hmn)
  · intro n z hz hzB
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact h1
    · exact absurd hzB (hnet_sub n (Finset.mem_coe.mpr h2)).2

/-- 精确等价推论：在 `exists_siteApprox_of_boundary_finset` 构造的 `A` 上，
    `z ∈ A.sites n ∧ z ∈ B ↔ z ∈ Bfin n`。 -/
theorem mem_boundary_iff_of_siteApprox {K B : Set P} {A : SiteApprox K} {Bfin : ℕ → Finset P}
    (hBfin_sub : ∀ n, (Bfin n : Set P) ⊆ B)
    (hsub : ∀ n, Bfin n ⊆ A.sites n)
    (honB : ∀ n, ∀ z ∈ A.sites n, z ∈ B → z ∈ Bfin n)
    (n : ℕ) (z : P) :
    (z ∈ A.sites n ∧ z ∈ B) ↔ z ∈ Bfin n :=
  ⟨fun ⟨h1, h2⟩ => honB n z h1 h2, fun h => ⟨hsub n h, hBfin_sub n (Finset.mem_coe.mpr h)⟩⟩

/-! ## 第二部分：任意紧 `T0 ⊇ arcTarget F l r apex` 的显式采样构造 -/

/-- 显式核验 `m = 0` 时的 `arcFinset` 恰为三端点 `{F.atAngle apex, F.atAngle l, F.atAngle r}`。 -/
theorem arcFinset_zero_eq (F : CircleChart) (l r apex : ℝ) :
    arcFinset F l r apex 0 = {F.atAngle apex, F.atAngle l, F.atAngle r} := by
  ext z
  simp only [arcFinset, dyadicGrid, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range, pow_zero]
  constructor
  · rintro (rfl | ⟨s, ⟨k, hk, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · right; left; simp [dyadicPt]
      · right; right; simp [dyadicPt]
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨l, ⟨0, by omega, by simp [dyadicPt]⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨1, by omega, by simp [dyadicPt]⟩, rfl⟩

/-- 主定理 1：对任意紧 `T0 ⊆ P` 与 `l ≤ r`，只要 `arcTarget F l r apex ⊆ T0`，
    即可用非边界子集 `T0 \ arcTarget F l r apex` 的有限网与 `arcFinset`（基于 `dyadicGrid`）
    构造 `A_T0 : SiteApprox T0`，同时满足：
    1. `Antitone A_T0.err`（且 `A_T0.err m = max (F.r * ((r - l) / 2^m)) ((1/2)^m)`）；
    2. `A_T0.mono : Monotone A_T0.sites`；
    3. `hT0_sub : ∀ m, arcFinset F l r apex m ⊆ A_T0.sites m`；
    4. `hT0_onB : ∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget F l r apex → z ∈ arcFinset F l r apex m`。 -/
theorem exists_siteApprox_of_arcTarget (F : CircleChart) {l r : ℝ} (hlr : l ≤ r) (apex : ℝ)
    {T0 : Set P} (hT0 : IsCompact T0) (hB : arcTarget F l r apex ⊆ T0) :
    ∃ A_T0 : SiteApprox T0,
      A_T0.err = (fun m => max (F.r * ((r - l) / (2 : ℝ) ^ m)) ((1 / 2 : ℝ) ^ m)) ∧
      Antitone A_T0.err ∧
      Monotone A_T0.sites ∧
      (∀ m, arcFinset F l r apex m ⊆ A_T0.sites m) ∧
      (∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget F l r apex → z ∈ arcFinset F l r apex m) := by
  let Aarc := arcSiteApprox F hlr apex
  have heB_anti : Antitone Aarc.err := by
    intro m n hmn
    change F.r * ((r - l) / (2 : ℝ) ^ n) ≤ F.r * ((r - l) / (2 : ℝ) ^ m)
    apply mul_le_mul_of_nonneg_left _ F.pos.le
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr hlr) (by positivity)
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn
  obtain ⟨A_T0, herr_eq, hanti, hsub, honB⟩ :=
    exists_siteApprox_of_boundary_finset hT0 hB Aarc.sites Aarc.err
      Aarc.err_nonneg heB_anti Aarc.tendsto_err Aarc.subset Aarc.mono Aarc.approx
  exact ⟨A_T0, herr_eq, hanti, A_T0.mono, hsub, honB⟩

/-- 显式说明 `l ≤ r` 在 `arcFinset 0 ⊆ arcTarget` 中的必要性：
    若 `r < l` 且 `F.atAngle l ≠ F.atAngle apex`，则 `arcFinset F l r apex 0` 甚至不包含于 `arcTarget F l r apex`。 -/
theorem not_arcFinset_zero_subset_arcTarget_of_gt (F : CircleChart) {l r : ℝ} (hgt : r < l)
    (apex : ℝ) (hne : F.atAngle l ≠ F.atAngle apex) :
    ¬ ((arcFinset F l r apex 0 : Set P) ⊆ arcTarget F l r apex) := by
  intro hsub
  have hl_mem : F.atAngle l ∈ (arcFinset F l r apex 0 : Set P) := by
    rw [Finset.mem_coe, arcFinset_zero_eq]; simp
  have htarget := hsub hl_mem
  rcases htarget with heq | ⟨t, ⟨ht1, ht2⟩, _⟩
  · exact hne heq
  · linarith

/-- 直接对接 `DT.RealConfigJointData` 的 `T0` 采样构造引理。 -/
theorem exists_T0_siteApprox_for_realConfig (D : RealConfigJointData)
    (hT0_compact : IsCompact D.T0)
    (hT0_B : arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ ⊆ D.T0) :
    ∃ A_T0 : SiteApprox D.T0,
      Antitone A_T0.err ∧
      Monotone A_T0.sites ∧
      (∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m) ∧
      (∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
        z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m) := by
  obtain ⟨A_T0, _, hanti, hmono, hsub, honB⟩ :=
    exists_siteApprox_of_arcTarget D.F₀ D.hlr₀.le D.apex₀ hT0_compact hT0_B
  exact ⟨A_T0, hanti, hmono, hsub, honB⟩

/-! ## 第三部分：`D.Core` 半中央圆与双臂对称采样 -/

/-- 右半中央圆边界集合：`{zCorner} ∪ cArc X '' [0, 1]`（与 `RealConfigJointData.hcent_Core` 完全一致）。 -/
def centralRightB (X : ℝ) : Set P :=
  insert zCorner (cArc X '' Icc 0 1)

/-- 双臂中央圆二进有限集（与 `Integrated.lower_without_initial_mesh` 的 `hCore_sub`/`hCore_onB` 完全一致）。 -/
def centralBilateralFinset (F_c : CircleChart) (X : ℝ) (d : ℕ) : Finset P :=
  arcFinset F_c (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (3 * Real.pi / 2) d

/-- 右半中央圆二进有限集：
    - `d = 0` 时取 `{zCorner, cArc X 1}`；
    - `d = n + 1` 时取 `insert zCorner ((dyadicGrid (π/2 - 2X) (π/2) n).image F_c.atAngle)`，
      恰好是 `centralBilateralFinset F_c X (n + 1)` 在右半平面的精确半网。 -/
def centralRightFinset (F_c : CircleChart) (X : ℝ) : ℕ → Finset P
  | 0 => {zCorner, cArc X 1}
  | n + 1 => insert zCorner ((dyadicGrid (Real.pi / 2 - 2 * X) (Real.pi / 2) n).image F_c.atAngle)

/-- 右半中央圆二进网格误差界：`2X / 2^(d - 1)`（在 `ℕ` 上 `0 - 1 = 0`, `(n+1) - 1 = n`）。 -/
def centralRightErr (X : ℝ) (d : ℕ) : ℝ :=
  (2 * X) / (2 : ℝ) ^ (d - 1)

private lemma central_atAngle_mirrorX_eq (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (t : ℝ) :
    mirrorX (F_c.atAngle t) = F_c.atAngle (Real.pi - t) := by
  apply PiLp.ext; intro i; fin_cases i
  · change -(F_c.atAngle t 0) = F_c.atAngle (Real.pi - t) 0
    rw [F_c.x, F_c.x, hc, hr, Real.cos_pi_sub]; simp
  · change F_c.atAngle t 1 = F_c.atAngle (Real.pi - t) 1
    rw [F_c.y, F_c.y, hc, hr, Real.sin_pi_sub]

private lemma dyadicPt_right_eq_bilateral (X : ℝ) (n k : ℕ) :
    dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2) n k =
      dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (n + 1) k := by
  unfold dyadicPt
  rw [pow_succ]
  ring

private lemma pi_sub_dyadicPt_bilateral (X : ℝ) (n k : ℕ) (hk : k ≤ 2 ^ (n + 1)) :
    Real.pi - dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (n + 1) k =
      dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2) n (2 ^ (n + 1) - k) := by
  unfold dyadicPt
  have hcast : ((2 ^ (n + 1) - k : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, pow_succ]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h2]
  ring

/-- `centralRightB X` 全部落在右半平面 `0 ≤ z 0`。 -/
theorem centralRightB_x_nonneg {X : ℝ} (hX0 : 0 < X) (hXw : 2 * X ≤ Real.pi) :
    ∀ z ∈ centralRightB X, 0 ≤ z 0 := by
  rintro z (rfl | ⟨u, ⟨hu0, hu1⟩, rfl⟩)
  · simp [zCorner]
  · change 0 ≤ Real.cos (Real.pi / 2 - 2 * X * u)
    rw [Real.cos_pi_div_two_sub]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)

theorem centralRightFinset_subset_rightB (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) {X : ℝ} (hX0 : 0 < X) (d : ℕ) :
    (centralRightFinset F_c X d : Set P) ⊆ centralRightB X := by
  cases d with
  | zero =>
    intro z hz
    simp only [centralRightFinset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
  | succ n =>
    intro z hz
    simp only [centralRightFinset, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨t, ht, rfl⟩
    · exact Set.mem_insert _ _
    · have htIcc : t ∈ Icc (Real.pi / 2 - 2 * X) (Real.pi / 2) :=
        dyadicGrid_subset_Icc (by linarith) n ht
      refine Set.mem_insert_of_mem _ ⟨(Real.pi / 2 - t) / (2 * X), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith [htIcc.2]) (by linarith)
      · exact (div_le_one (by linarith)).mpr (by linarith [htIcc.1])
      · rw [← centralCircle_atAngle_eq_cArc F_c hc hr]
        congr 1
        have h2X : 2 * X ≠ 0 := by linarith
        field_simp [h2X]
        ring

theorem centralRightFinset_mono (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X : ℝ) :
    Monotone (centralRightFinset F_c X) := by
  refine monotone_nat_of_le_succ fun d z hz => ?_
  cases d with
  | zero =>
    simp only [centralRightFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · right
      refine Finset.mem_image.mpr ⟨Real.pi / 2 - 2 * X, left_mem_dyadicGrid _ _ 0, ?_⟩
      have := centralCircle_atAngle_eq_cArc F_c hc hr X 1
      simpa using this
  | succ n =>
    simp only [centralRightFinset, Finset.mem_insert, Finset.mem_image] at hz ⊢
    rcases hz with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, dyadicGrid_mono _ _ (Nat.le_succ n) ht, rfl⟩

/-- `centralRightFinset` 总是双臂 `centralBilateralFinset` 的子集。 -/
theorem centralRightFinset_subset_bilateral (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X : ℝ) (d : ℕ) :
    centralRightFinset F_c X d ⊆ centralBilateralFinset F_c X d := by
  cases d with
  | zero =>
    intro z hz
    simp only [centralRightFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [centralBilateralFinset, arcFinset, Finset.mem_insert]
    rcases hz with rfl | rfl
    · exact Or.inl (centralCircle_atAngle_apex_eq_zCorner F_c hc hr).symm
    · right
      refine Finset.mem_image.mpr ⟨Real.pi / 2 - 2 * X, left_mem_dyadicGrid _ _ 0, ?_⟩
      have := centralCircle_atAngle_eq_cArc F_c hc hr X 1
      simpa using this
  | succ n =>
    intro z hz
    simp only [centralRightFinset, Finset.mem_insert, Finset.mem_image] at hz
    rw [centralBilateralFinset, arcFinset, Finset.mem_insert]
    rcases hz with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl (centralCircle_atAngle_apex_eq_zCorner F_c hc hr).symm
    · right
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      have hk_lt : k < 2 ^ (n + 1) + 1 := by
        have := Finset.mem_range.mp hk
        have hle : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
        omega
      refine Finset.mem_image.mpr ⟨dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2 + 2 * X) (n + 1) k,
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩, ?_⟩
      rw [dyadicPt_right_eq_bilateral]

/-- 双臂 `centralBilateralFinset` 完全被 `centralRightFinset` 及其 `mirrorX` 镜像覆盖。 -/
theorem centralBilateralFinset_subset_right_union_mirror (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X : ℝ) (d : ℕ) :
    centralBilateralFinset F_c X d ⊆
      centralRightFinset F_c X d ∪ (centralRightFinset F_c X d).image mirrorX := by
  cases d with
  | zero =>
    intro z hz
    rw [centralBilateralFinset, arcFinset_zero_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · refine Finset.mem_union_left _ ?_
      rw [centralCircle_atAngle_apex_eq_zCorner F_c hc hr]
      simp [centralRightFinset]
    · refine Finset.mem_union_left _ ?_
      have heq : F_c.atAngle (Real.pi / 2 - 2 * X) = cArc X 1 := by
        simpa using centralCircle_atAngle_eq_cArc F_c hc hr X 1
      rw [heq]
      simp [centralRightFinset]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨cArc X 1, by simp [centralRightFinset], ?_⟩)
      have heq : cArc X 1 = F_c.atAngle (Real.pi / 2 - 2 * X) := by
        simpa using (centralCircle_atAngle_eq_cArc F_c hc hr X 1).symm
      rw [heq, central_atAngle_mirrorX_eq F_c hc hr]
      congr 1; ring
  | succ n =>
    intro z hz
    rw [centralBilateralFinset, arcFinset, Finset.mem_insert] at hz
    rcases hz with rfl | hgrid
    · refine Finset.mem_union_left _ ?_
      rw [centralCircle_atAngle_apex_eq_zCorner F_c hc hr]
      exact Finset.mem_insert_self _ _
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hgrid
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      have hkle : k ≤ 2 ^ (n + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hhalf : k ≤ 2 ^ n
      · refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
        refine ⟨dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2) n k,
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hhalf), rfl⟩, ?_⟩
        rw [dyadicPt_right_eq_bilateral]
      · have hgt : 2 ^ n < k := Nat.lt_of_not_ge hhalf
        let k' := 2 ^ (n + 1) - k
        have hk'_le : k' ≤ 2 ^ n := by
          have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
          omega
        let s := dyadicPt (Real.pi / 2 - 2 * X) (Real.pi / 2) n k'
        have hs_mem : F_c.atAngle s ∈ centralRightFinset F_c X (n + 1) :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨s, Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (Nat.lt_succ_of_le hk'_le), rfl⟩, rfl⟩)
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨F_c.atAngle s, hs_mem, ?_⟩)
        rw [central_atAngle_mirrorX_eq F_c hc hr]
        congr 1
        have hsub := pi_sub_dyadicPt_bilateral X n k hkle
        dsimp only [s, k']
        linarith

/-- 精确对称分解等式：右半中央圆二进网及其 `mirrorX` 镜像之并**精确等于**双臂中央圆二进网。 -/
theorem centralRightFinset_union_mirror_eq (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) (X : ℝ) (d : ℕ) :
    centralRightFinset F_c X d ∪ (centralRightFinset F_c X d).image mirrorX =
      centralBilateralFinset F_c X d := by
  apply Finset.Subset.antisymm
  · refine Finset.union_subset (centralRightFinset_subset_bilateral F_c hc hr X d) ?_
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact bilateral_central_arcFinset_mirrorX F_c hc hr X d w
      (centralRightFinset_subset_bilateral F_c hc hr X d hw)
  · exact centralBilateralFinset_subset_right_union_mirror F_c hc hr X d

theorem centralRightErr_nonneg {X : ℝ} (hX0 : 0 < X) (d : ℕ) :
    0 ≤ centralRightErr X d := by
  unfold centralRightErr
  positivity

theorem centralRightErr_anti {X : ℝ} (hX0 : 0 < X) :
    Antitone (centralRightErr X) := by
  intro m n hmn
  unfold centralRightErr
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le_sub_right hmn 1)

theorem centralRightErr_tendsto (X : ℝ) :
    Tendsto (centralRightErr X) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (2 * X) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_dyadic_step (2 * X)
  have hsub : Tendsto (fun d : ℕ => d - 1) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, fun _ _ => le_rfl⟩)
      (tendsto_sub_atTop_nat 1)
  exact h1.comp hsub

/-- `centralRightFinset` 以显式误差 `centralRightErr X d` 逼近右半中央圆边界 `centralRightB X`。 -/
theorem centralRightFinset_approx (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) {X : ℝ} (hX0 : 0 < X) (d : ℕ) :
    ∀ z ∈ centralRightB X, ∃ y ∈ centralRightFinset F_c X d, dist z y ≤ centralRightErr X d := by
  intro z hz
  rcases hz with rfl | ⟨u, ⟨hu0, hu1⟩, rfl⟩
  · refine ⟨zCorner, by cases d <;> simp [centralRightFinset], ?_⟩
    rw [dist_self]
    exact centralRightErr_nonneg hX0 d
  · cases d with
    | zero =>
      refine ⟨cArc X 1, by simp [centralRightFinset], ?_⟩
      have h1 : cArc X u = F_c.atAngle (Real.pi / 2 - 2 * X * u) :=
        (centralCircle_atAngle_eq_cArc F_c hc hr X u).symm
      have h2 : cArc X 1 = F_c.atAngle (Real.pi / 2 - 2 * X * 1) :=
        (centralCircle_atAngle_eq_cArc F_c hc hr X 1).symm
      rw [h1, h2]
      calc
        dist (F_c.atAngle (Real.pi / 2 - 2 * X * u)) (F_c.atAngle (Real.pi / 2 - 2 * X * 1))
            ≤ F_c.r * |(Real.pi / 2 - 2 * X * u) - (Real.pi / 2 - 2 * X * 1)| :=
              F_c.dist_atAngle_le _ _
        _ = 1 * |2 * X * (1 - u)| := by rw [hr]; congr 2; ring
        _ = 2 * X * (1 - u) := by rw [one_mul, abs_of_nonneg (by nlinarith)]
        _ ≤ 2 * X := by nlinarith
        _ = centralRightErr X 0 := by simp [centralRightErr]
    | succ n =>
      set t : ℝ := Real.pi / 2 - 2 * X * u
      have ht : t ∈ Icc (Real.pi / 2 - 2 * X) (Real.pi / 2) :=
        ⟨by dsimp only [t]; nlinarith, by dsimp only [t]; nlinarith⟩
      obtain ⟨s, hs, hst⟩ := dyadicGrid_approx (by linarith : Real.pi / 2 - 2 * X ≤ Real.pi / 2) n t ht
      refine ⟨F_c.atAngle s, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩), ?_⟩
      rw [← centralCircle_atAngle_eq_cArc F_c hc hr X u]
      calc
        dist (F_c.atAngle t) (F_c.atAngle s) ≤ F_c.r * |t - s| := F_c.dist_atAngle_le t s
        _ = |s - t| := by rw [hr, one_mul, abs_sub_comm]
        _ ≤ (Real.pi / 2 - (Real.pi / 2 - 2 * X)) / (2 : ℝ) ^ n := hst
        _ = centralRightErr X (n + 1) := by unfold centralRightErr; congr 1; ring

/-- 通用 `Core` 半中央圆采样定理：对任意紧 `Core ⊇ centralRightB X` 与任意单调趋于无穷的 `d_c`，
    构造 `A_core : SiteApprox Core`，同时满足 `Antitone A_core.err`、`Monotone A_core.sites`、
    以及与 `Integrated.lower_without_initial_mesh` 完全一致的 `hCore_sub`、`hCore_onB`。 -/
theorem exists_core_siteApprox_general (F_c : CircleChart)
    (hc : F_c.center = 0) (hr : F_c.r = 1) {X : ℝ} (hX0 : 0 < X)
    {Core : Set P} (hCore_compact : IsCompact Core) (hCore_B : centralRightB X ⊆ Core)
    (d_c : ℕ → ℕ) (hdc_mono : Monotone d_c) (hdc_lim : Tendsto d_c atTop atTop) :
    ∃ A_core : SiteApprox Core,
      Antitone A_core.err ∧
      Monotone A_core.sites ∧
      (∀ n, centralRightFinset F_c X (d_c n) ⊆ A_core.sites n) ∧
      (∀ n, centralBilateralFinset F_c X (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX) ∧
      (∀ n, ∀ z ∈ A_core.sites n, z ∈ centralRightB X →
        z ∈ centralBilateralFinset F_c X (d_c n)) := by
  let Bfin : ℕ → Finset P := fun n => centralRightFinset F_c X (d_c n)
  let eB : ℕ → ℝ := fun n => centralRightErr X (d_c n)
  have heB_nn : ∀ n, 0 ≤ eB n := fun n => centralRightErr_nonneg hX0 (d_c n)
  have heB_anti : Antitone eB := fun _ _ h => centralRightErr_anti hX0 (hdc_mono h)
  have heB_lim : Tendsto eB atTop (𝓝 0) := (centralRightErr_tendsto X).comp hdc_lim
  have hBfin_sub : ∀ n, (Bfin n : Set P) ⊆ centralRightB X :=
    fun n => centralRightFinset_subset_rightB F_c hc hr hX0 (d_c n)
  have hBfin_mono : Monotone Bfin :=
    (centralRightFinset_mono F_c hc hr X).comp hdc_mono
  have hBfin_approx : ∀ n, ∀ z ∈ centralRightB X, ∃ y ∈ Bfin n, dist z y ≤ eB n :=
    fun n => centralRightFinset_approx F_c hc hr hX0 (d_c n)
  obtain ⟨A_core, _, hanti, hsubR, honBR⟩ :=
    exists_siteApprox_of_boundary_finset hCore_compact hCore_B Bfin eB
      heB_nn heB_anti heB_lim hBfin_sub hBfin_mono hBfin_approx
  refine ⟨A_core, hanti, A_core.mono, hsubR, ?_, ?_⟩
  · intro n
    have hcov := centralBilateralFinset_subset_right_union_mirror F_c hc hr X (d_c n)
    exact hcov.trans (Finset.union_subset_union (hsubR n) (Finset.image_subset_image (hsubR n)))
  · intro n z hz hzB
    exact centralRightFinset_subset_bilateral F_c hc hr X (d_c n) (honBR n z hz hzB)

/-- 直接对接 `DT.RealConfigJointData` 的 `D.Core` 半中央圆采样构造（任意单调趋于无穷的 `d_c`）。 -/
theorem exists_core_siteApprox_for_realConfig (D : RealConfigJointData)
    (hCore_compact : IsCompact D.Core)
    (hCore_B : insert zCorner (cArc D.X '' Icc 0 1) ⊆ D.Core)
    (d_c : ℕ → ℕ) (hdc_mono : Monotone d_c) (hdc_lim : Tendsto d_c atTop atTop) :
    ∃ A_core : SiteApprox D.Core,
      Antitone A_core.err ∧
      Monotone A_core.sites ∧
      (∀ n, arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX) ∧
      (∀ n, ∀ z ∈ A_core.sites n,
        z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
        z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n)) := by
  obtain ⟨A_core, hanti, hmono, _, hsub, honB⟩ :=
    exists_core_siteApprox_general D.F_c D.hc_center D.hc_r D.hX_pos hCore_compact hCore_B d_c hdc_mono hdc_lim
  exact ⟨A_core, hanti, hmono, hsub, honB⟩

/-- 对称化核心 `SiteApprox`：`A_core.sites n ∪ (A_core.sites n).image mirrorX`
    给出 `D.Core ∪ mirrorX '' D.Core` 的 `mirrorX`-对称逼近，且在双臂中央圆周上精确无表外点。 -/
def symmetricCoreSiteApprox (D : RealConfigJointData) (A_core : SiteApprox D.Core) :
    SiteApprox (D.Core ∪ mirrorX '' D.Core) where
  sites := fun n => A_core.sites n ∪ (A_core.sites n).image mirrorX
  err := A_core.err
  err_nonneg := A_core.err_nonneg
  subset := by
    intro n z hz
    rw [Finset.mem_coe, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · exact Or.inl (A_core.subset n h1)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      exact Or.inr ⟨w, A_core.subset n hw, rfl⟩
  mono := fun _ _ hmn =>
    Finset.union_subset_union (A_core.mono hmn) (Finset.image_subset_image (A_core.mono hmn))
  approx := by
    intro n z hz
    rcases hz with h1 | ⟨w, hw, rfl⟩
    · obtain ⟨y, hy, hd⟩ := A_core.approx n z h1
      exact ⟨y, Finset.mem_union_left _ hy, hd⟩
    · obtain ⟨y, hy, hd⟩ := A_core.approx n w hw
      refine ⟨mirrorX y, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩), ?_⟩
      rwa [mirrorX_dist]
  tendsto_err := A_core.tendsto_err

theorem symmetricCoreSiteApprox_mirrorX (D : RealConfigJointData) (A_core : SiteApprox D.Core)
    (n : ℕ) {z : P} (hz : z ∈ (symmetricCoreSiteApprox D A_core).sites n) :
    mirrorX z ∈ (symmetricCoreSiteApprox D A_core).sites n := by
  dsimp only [symmetricCoreSiteApprox] at hz ⊢
  rw [Finset.mem_union] at hz ⊢
  rcases hz with h1 | h2
  · exact Or.inr (Finset.mem_image.mpr ⟨z, h1, rfl⟩)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
    rw [mirrorX_involutive]
    exact Or.inl hw

theorem symmetricCoreSiteApprox_onB (D : RealConfigJointData) (A_core : SiteApprox D.Core)
    (d_c : ℕ → ℕ)
    (hCore_onB : ∀ n, ∀ z ∈ A_core.sites n,
      z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
      z ∈ centralBilateralFinset D.F_c D.X (d_c n))
    (n : ℕ) {z : P} (hz : z ∈ (symmetricCoreSiteApprox D A_core).sites n)
    (hzB : z ∈ arcTarget D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2)) :
    z ∈ centralBilateralFinset D.F_c D.X (d_c n) := by
  have hdist : dist (0 : P) z = 1 := by
    have h0 : dist D.F_c.center z = D.F_c.r := by
      rcases hzB with rfl | ⟨t, _, rfl⟩
      · exact D.F_c.dist_center_atAngle _
      · exact D.F_c.dist_center_atAngle _
    rwa [D.hc_center, D.hc_r] at h0
  dsimp only [symmetricCoreSiteApprox] at hz
  rw [Finset.mem_union] at hz
  rcases hz with h1 | h2
  · exact hCore_onB n z h1 (D.hcent_Core.2 z (A_core.subset n h1) hdist)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
    have hdw : dist (0 : P) w = 1 := by
      have hm := mirrorX_dist (0 : P) w
      rw [mirrorX_zero] at hm
      linarith
    exact bilateral_central_arcFinset_mirrorX D.F_c D.hc_center D.hc_r D.X (d_c n) w
      (hCore_onB n w hw (D.hcent_Core.2 w (A_core.subset n hw) hdw))

/-! ## 第四部分：与 `DT.Lean13K.lower_without_initial_mesh` 的直接端到端对接 -/

/-- 一次性构造满足 `DT.Lean13K.lower_without_initial_mesh` 全部采样与调度前提的对象，
    并额外保证 `Antitone A_core.err`、`∀ n, 18 ≤ d_c n`（从而自动覆盖 `cxt0ArcFinset D.X`）。 -/
theorem exists_template_siteApprox_for_lower (D : RealConfigJointData)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_B : insert zCorner (cArc D.X '' Icc 0 1) ⊆ D.Core)
    (hT0_B : arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ ⊆ D.T0) :
    ∃ (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
      (depth : ℕ → ℕ) (subdiv : ℕ → ℕ → ℕ) (minSub : ℕ → ℕ) (d_c : ℕ → ℕ),
      Monotone depth ∧ Tendsto depth atTop atTop ∧
      (∀ j, Monotone (fun n => subdiv n j)) ∧
      Tendsto minSub atTop atTop ∧
      (∀ n, ∀ j < depth n, minSub n ≤ subdiv n j) ∧
      Antitone A_core.err ∧
      Antitone A_T0.err ∧
      Tendsto d_c atTop atTop ∧
      (∀ n, 18 ≤ d_c n) ∧
      (∀ j, Tendsto (fun n => subdiv n j) atTop atTop) ∧
      (∀ n,
        arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
          A_core.sites n ∪ (A_core.sites n).image mirrorX) ∧
      (∀ n, ∀ z ∈ A_core.sites n,
        z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
        z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n)) ∧
      (∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m) ∧
      (∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
        z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m) ∧
      (∀ n, cxt0ArcFinset D.X ⊆ A_core.sites n ∪ (A_core.sites n).image mirrorX) := by
  let d_c : ℕ → ℕ := fun n => n + 18
  have hdc_mono : Monotone d_c := fun _ _ h => Nat.add_le_add_right h 18
  have hdc_lim : Tendsto d_c atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 18) tendsto_id
  obtain ⟨A_core, hCore_anti, _, hCore_sub, hCore_onB⟩ :=
    exists_core_siteApprox_for_realConfig D hCore_compact hCore_B d_c hdc_mono hdc_lim
  obtain ⟨A_T0, hT0_anti, _, hT0_sub, hT0_onB⟩ :=
    exists_T0_siteApprox_for_realConfig D hT0_compact hT0_B
  refine ⟨A_core, A_T0, (fun n => n + 1), (fun n _ => n), id, d_c,
    (fun _ _ h => Nat.add_le_add_right h 1),
    tendsto_atTop_mono (fun n => Nat.le_add_right n 1) tendsto_id,
    (fun _ => monotone_id),
    tendsto_id,
    (fun _ _ _ => le_rfl),
    hCore_anti, hT0_anti, hdc_lim,
    (fun n => Nat.le_add_left 18 n),
    (fun _ => tendsto_id),
    hCore_sub, hCore_onB, hT0_sub, hT0_onB, ?_⟩
  intro n
  exact (cxt0ArcFinset_subset_bilateral_arcFinset D.F_c D.hc_center D.hc_r D.X
    (Nat.le_add_left 18 n)).trans (hCore_sub n)

/-- 不修改 `Integrated.lean` 直接调用 `DT.Lean13K.lower_without_initial_mesh`：
    仅由紧性与两条边界包含条件（`hCore_B`、`hT0_B`）自动消去全部 15 项采样与调度前提。 -/
theorem lower_without_initial_mesh_of_compact_template
    (D : RealConfigJointData)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (hCore_B : insert zCorner (cArc D.X '' Icc 0 1) ⊆ D.Core)
    (hT0_B : arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ ⊆ D.T0)
    (h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (hguards_core : ∀ n, Axial D.Core (Zheight n))
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0)
    (wallsCert : Lean13K.ReducedLocalWallsCert D)
    {U : ℝ} (hu : 1 ≤ U) {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h : P → ℝ) (cont : ContinuousOn h D.K)
    (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E)
    (hlabelsR : ∀ x ∈ Lean13K.rightPool D, ∀ y ∈ Lean13K.rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (h00 : Check D.K (Lean13K.rightTag D) h (shell (right D.K) D.E D.m D.k) 0 0)
    (h01 : Check D.K (Lean13K.rightTag D) h (shell (right D.K) D.E D.m D.k) 0 1)
    (h00_pool : CoverageLedger.CellOK (Lean13K.rightPool D) (Lean13K.rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D))
    (h01_pool : CoverageLedger.CellOK (Lean13K.rightPool D) (Lean13K.rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ Lean13K.rightPool D)
      (shell (right D.K) D.E D.m D.k 1))
    (reg : Regular D.K A h) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨A_core, A_T0, depth, subdiv, minSub, d_c,
    hdepth_mono, hdepth_lim, hsub_mono, hminSub_lim, hminSub_le,
    _, hT0_err_anti, hdc_lim, _, hsub_lim,
    hCore_sub, hCore_onB, hT0_sub, hT0_onB, _⟩ :=
    exists_template_siteApprox_for_lower D hCore_compact hT0_compact hCore_B hT0_B
  exact Lean13K.lower_without_initial_mesh D hCore_compact hT0_compact A_core A_T0
    depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le
    hT0_err_anti d_c hdc_lim hsub_lim hCore_sub hCore_onB hT0_sub hT0_onB
    h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
    hguards_core hE1_lo hE1_hi hCore_wing wallsCert
    hu exc count incl h cont cal hlabelsR hmirror_h h00 h01 h00_pool h01_pool reg

/-! ## 公理审计 (`#print axioms`) -/

#print axioms exists_finite_net_subset
#print axioms exists_monotone_nets_subset
#print axioms exists_siteApprox_of_boundary_finset
#print axioms mem_boundary_iff_of_siteApprox
#print axioms arcFinset_zero_eq
#print axioms exists_siteApprox_of_arcTarget
#print axioms not_arcFinset_zero_subset_arcTarget_of_gt
#print axioms exists_T0_siteApprox_for_realConfig
#print axioms centralRightB_x_nonneg
#print axioms centralRightFinset_subset_rightB
#print axioms centralRightFinset_mono
#print axioms centralRightFinset_subset_bilateral
#print axioms centralBilateralFinset_subset_right_union_mirror
#print axioms centralRightFinset_union_mirror_eq
#print axioms centralRightErr_nonneg
#print axioms centralRightErr_anti
#print axioms centralRightErr_tendsto
#print axioms centralRightFinset_approx
#print axioms exists_core_siteApprox_general
#print axioms exists_core_siteApprox_for_realConfig
#print axioms symmetricCoreSiteApprox
#print axioms symmetricCoreSiteApprox_mirrorX
#print axioms symmetricCoreSiteApprox_onB
#print axioms exists_template_siteApprox_for_lower
#print axioms lower_without_initial_mesh_of_compact_template

end
end Lean20K
end DT
